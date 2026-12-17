"""Windows guard extracted from GHKK_6N1/run.py and GHKK_6W/replay_resolution.py."""
import ctypes as C, ctypes.wintypes as W, json, os, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parent
GIB = 1024**3
def atomic_json(p,v):
    t=p.with_suffix(p.suffix+'.tmp'); t.write_text(json.dumps(v,indent=2),encoding='utf-8'); os.replace(t,p)
# Windows Job Object: enforce aggregate job commit limit, terminate entire job on close.
class BasicLimit(C.Structure):
    _fields_=[('PerProcessUserTimeLimit',C.c_longlong),('PerJobUserTimeLimit',C.c_longlong),('LimitFlags',W.DWORD),('MinimumWorkingSetSize',C.c_size_t),('MaximumWorkingSetSize',C.c_size_t),('ActiveProcessLimit',W.DWORD),('Affinity',C.c_size_t),('PriorityClass',W.DWORD),('SchedulingClass',W.DWORD)]
class IOCounters(C.Structure):
    _fields_=[(x,C.c_ulonglong) for x in ('ReadOperationCount','WriteOperationCount','OtherOperationCount','ReadTransferCount','WriteTransferCount','OtherTransferCount')]
class ExtendedLimit(C.Structure):
    _fields_=[('BasicLimitInformation',BasicLimit),('IoInfo',IOCounters),('ProcessMemoryLimit',C.c_size_t),('JobMemoryLimit',C.c_size_t),('PeakProcessMemoryUsed',C.c_size_t),('PeakJobMemoryUsed',C.c_size_t)]
class MemoryStatus(C.Structure):
    _fields_=[('dwLength',W.DWORD),('dwMemoryLoad',W.DWORD)]+[(x,C.c_ulonglong) for x in ('ullTotalPhys','ullAvailPhys','ullTotalPageFile','ullAvailPageFile','ullTotalVirtual','ullAvailVirtual','ullAvailExtendedVirtual')]
class Job:
    def __init__(self,limit):
        k=self.k=C.WinDLL('kernel32',use_last_error=True)
        k.CreateJobObjectW.argtypes=[C.c_void_p,W.LPCWSTR]; k.CreateJobObjectW.restype=W.HANDLE
        k.SetInformationJobObject.argtypes=[W.HANDLE,C.c_int,C.c_void_p,W.DWORD]; k.SetInformationJobObject.restype=W.BOOL
        k.QueryInformationJobObject.argtypes=[W.HANDLE,C.c_int,C.c_void_p,W.DWORD,C.c_void_p]; k.QueryInformationJobObject.restype=W.BOOL
        k.AssignProcessToJobObject.argtypes=[W.HANDLE,W.HANDLE]; k.AssignProcessToJobObject.restype=W.BOOL
        k.TerminateJobObject.argtypes=[W.HANDLE,W.UINT]; k.TerminateJobObject.restype=W.BOOL
        k.CloseHandle.argtypes=[W.HANDLE]; k.CloseHandle.restype=W.BOOL
        self.h=k.CreateJobObjectW(None,None)
        if not self.h: raise C.WinError(C.get_last_error())
        lim=ExtendedLimit(); lim.BasicLimitInformation.LimitFlags=0x2000|0x200 # KILL_ON_JOB_CLOSE | JOB_MEMORY
        lim.JobMemoryLimit=int(limit)
        try:
            if not k.SetInformationJobObject(self.h,9,C.byref(lim),C.sizeof(lim)): raise C.WinError(C.get_last_error())
        except BaseException: self.close(); raise
    def assign(self,p):
        if not self.k.AssignProcessToJobObject(self.h,int(p._handle)): raise C.WinError(C.get_last_error())
    def peak(self):
        info=ExtendedLimit()
        if not self.k.QueryInformationJobObject(self.h,9,C.byref(info),C.sizeof(info),None): raise C.WinError(C.get_last_error())
        return int(info.PeakJobMemoryUsed)
    def close(self):
        if self.h:
            self.k.CloseHandle(self.h); self.h=None
    def kill(self):
        if self.h: self.k.TerminateJobObject(self.h,1)

def mem_status():
    m=MemoryStatus(); m.dwLength=C.sizeof(m)
    k=C.WinDLL('kernel32',use_last_error=True); k.GlobalMemoryStatusEx.argtypes=[C.POINTER(MemoryStatus)]; k.GlobalMemoryStatusEx.restype=W.BOOL
    if not k.GlobalMemoryStatusEx(C.byref(m)): raise C.WinError(C.get_last_error())
    return m.ullAvailPhys,m.ullAvailPageFile

def invoke(work, name, command, seconds, records):
    lowest = min(mem_status())
    if lowest < 3 * GIB:
        raise RuntimeError(f"Insufficient physical memory or commit for {name}")
    stdout = work / f"{name}.stdout"
    stderr = work / f"{name}.stderr"
    job = Job(5 * GIB)
    start = time.monotonic()
    reason = None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            proc = subprocess.Popen(command, cwd=ROOT, stdout=out, stderr=err,
                                    env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
            try:
                job.assign(proc)
            except OSError:
                proc.kill()
                proc.wait()
                raise
            while proc.poll() is None:
                lowest = min(lowest, *mem_status())
                if lowest < 3 * GIB or job.peak() >= 0.97 * 5 * GIB:
                    reason = "memory"
                elif time.monotonic() - start >= seconds:
                    reason = "wall time"
                if reason:
                    job.kill()
                    proc.wait()
                    break
                time.sleep(0.2)
        records[name] = {"exit_code": proc.returncode, "stop_reason": reason,
                         "elapsed_seconds": round(time.monotonic() - start, 2),
                         "peak_job_commit_gib": round(job.peak() / GIB, 3),
                         "minimum_available_gib": round(lowest / GIB, 3)}
        atomic_json(work / "guards.json", records)
    finally:
        job.close()
    if proc.returncode or reason:
        raise RuntimeError(f"Replay {name} failed. See {stdout} and {stderr}")
    print(name, records[name], flush=True)
    return stdout


