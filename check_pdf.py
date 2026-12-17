"""Optional PDF text check with pypdf, outside the Lean verification."""
import json
from pathlib import Path
from hashlib import sha256
import pypdf
from verify_manuscript import normalize, plain

pdf = Path("Projected-Census-v2.pdf")
pages = pypdf.PdfReader(pdf).pages
body = []
for i,page in enumerate(pages,1):
    raw = page.extract_text().removeprefix("PROJECTED CENSUS / v2\n")
    assert raw.startswith(f"{i}\n"), i
    body.append(raw.removeprefix(f"{i}\n"))
assert normalize(plain) == normalize("".join(body))
print(json.dumps(dict(pages=len(pages), normalized_characters=len(normalize(plain)),
                      sha256=sha256(pdf.read_bytes()).hexdigest(), pypdf=pypdf.__version__)))
