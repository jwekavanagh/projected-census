from pathlib import Path
from html.parser import HTMLParser
from hashlib import sha256
import csv,re,unicodedata,subprocess,sys
base=Path(__file__).resolve().parent
s=(base/'manuscript.txt').read_text(encoding='utf8')
html=(base/'Projected-Census-v2.html').read_text(encoding='utf8')
def claims(t):
    return re.findall(r'^(?:### )?((?:Definition|Theorem|Corollary|Lemma) [0-9]+\.[0-9]+)',t,re.M)
assert claims(s)==['Definition 2.1', 'Definition 2.2', 'Theorem 2.3', 'Theorem 2.4', 'Corollary 2.5', 'Lemma 3.1', 'Theorem 4.1', 'Lemma 5.1', 'Theorem 5.2'] and len(claims(s))==9
assert 'These results do not resolve P versus NP or establish comparator existence unconditionally.' in html

assert 'from **one** through ⌊b/2⌋' in s and 'try every bounded arity' in s
assert 'from **all** trials' in s and 'Q² ≥ M' in s
assert not re.search(r'(?i)\bv(?:1\.1|2\.0|1\.0\.0)\b',s+html)
refs=set(re.findall(r'\b[A-Z][a-zA-Z]+\.\w+',s))-{'Classical.choice','Quot.sound'}
def expand(n):
    if n.startswith('CensusReview.'): return n
    return 'ProjectedCensus'+('' if n.startswith('FV8') else 'FV2')+n
def correspondence(inv):
    seen=set()
    lines=set()
    rows=0
    for line in (base/'CORRESPONDENCE.md').read_text(encoding='utf8').splitlines():
        if not re.match(r'^\| \d',line): continue
        span,role,detail,raw=[x.strip() for x in line.strip('|').split('|')]
        lo,*hi=map(int,span.split('-'))
        lines.update(range(lo,(hi or [lo])[0]+1))
        rows+=1
        if raw=='-':
            assert role in {'Context','Scope'}
            continue
        names={n.strip(chr(96)) for n in raw.split()}
        for n in names: assert expand(n) in inv,n
        assert role in {'Definition','Scope'} or any(inv[expand(n)]['kind']=='proof' for n in names),span
        seen.update(names)
    assert lines==set(range(1,len(s.splitlines())+1)) and rows==85
    for ref in refs: assert expand(ref) in inv,ref
    print(rows,'ranges,',len(lines),'lines,',len(seen),'indexed declarations')
    return seen
class Check(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids=set()
        self.links=[]
        self.stack=[]
        self.body=[]
    def handle_starttag(self,tag,attrs):
        if tag!='meta': self.stack.append(tag)
        a=dict(attrs)
        if 'id' in a:
            assert a['id'] not in self.ids
            self.ids.add(a['id'])
        if tag=='a':self.links.append(a['href'])
    def handle_endtag(self,tag):
        assert self.stack.pop()==tag
    def handle_data(self,t):
        if 'main' in self.stack and 'details' not in self.stack:self.body.append(t)
c=Check()
c.feed(html)
c.close()
assert not c.stack
assert all(x[1:] in c.ids for x in c.links if x.startswith('#'))
assert {'#ref-'+str(i) for i in range(1,12)}<=set(c.links)
assert len([x for x in c.links if x.startswith('https://')])==11
def normalize(t):
    return ''.join(unicodedata.normalize('NFKC',t.replace('ᵧ','y')).split())
plain=re.sub(r'^(?:#{1,3}|[-@!=>]) ','',s,flags=re.M).replace('**','')
plain=re.sub(r'[_^]\{([^{}]+)\}',r'\1',plain)
assert normalize(plain)==normalize(''.join(c.body))
assert not re.search(r'[_^]\{|\*\*|�',html)
print('Verified',len(claims(s)),'numbered items,',len(refs),'Lean names, 11 citations, internal targets and full text round-trip.')
print('HTML SHA-256',sha256(html.encode()).hexdigest())
