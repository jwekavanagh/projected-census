"""Build the offline reading copy from the UTF-8 source using only Python."""
from pathlib import Path
from html import escape
import re

root=Path(__file__).resolve().parent
lines=(root/'manuscript.txt').read_text(encoding='utf8').splitlines()
title=lines[0][2:]
out=['<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">',
     '<title>'+escape(title)+' · v2</title>', '''<style>
*{box-sizing:border-box}html{background:#f5f4ef;color:#172738}
body{margin:0 auto;max-width:52rem;background:white;padding:clamp(1rem,5vw,4rem);font:1.14rem/1.58 Georgia,"Times New Roman",serif;overflow-wrap:anywhere}
h1,h2,h3{line-height:1.17;text-wrap:balance;break-after:avoid;color:#113951}
h1{font-size:clamp(1.9rem,5vw,2.68rem);letter-spacing:-.025em;margin:0 0 1rem}
h2{font-size:1.56em;margin:2rem 0 .85rem;border-top:1px solid #a7bec3;padding-top:1rem}
h3{font-size:1.16em;margin:1.55rem 0 .6rem}p{margin:.75rem 0;orphans:3;widows:3}
.meta,nav,summary{font: .92rem/1.5 system-ui,sans-serif;color:#355e66;margin:.35rem 0}
details{margin-top:1.25rem}summary{cursor:pointer}nav a{display:block;padding:.14rem 0}
a{color:#086462;text-underline-offset:.15em}strong{color:#12394c}
.eq{text-align:center;font-family:"Cambria Math","Times New Roman",serif;white-space:pre-wrap;break-inside:avoid}
sup,sub{font-size:75%;line-height:0}aside{border-left:3px solid #14736f;padding:.4rem 1rem;font-weight:bold}
li{margin:.4rem 0}ul{padding-left:1.25em}pre{font-size:.85em;white-space:pre-wrap;background:#f0f6f6;padding:.85rem}
.ref{font-size:.92em;padding-left:2rem;text-indent:-2rem;break-inside:avoid}
@page{size:A4;margin:20mm 21mm;@bottom-center{content:counter(page);font:9pt Georgia;color:#355e66}@top-left{content:"PROJECTED CENSUS    /    v2";font:8pt Arial;color:#355e66}}@page :first{@top-left{content:none}}
@media print{html,body{background:white;color:black}body{font-size:10.8pt;line-height:1.35;max-width:none;padding:0}h1{font-size:22pt}h2{font-size:15pt}details{display:none}a{color:inherit;text-decoration:none}.meta{font-size:9pt}pre{break-inside:avoid}h2,h3,li,aside{break-inside:avoid}h2{margin:1.2rem 0 .65rem;padding-top:.65rem}h3{margin:1rem 0 .45rem}}
</style><body><main>''']
def fmt(s):
    s=escape(s)
    s=re.sub(r'\*\*(.+?)\*\*',r'<strong>\1</strong>',s)
    for key,tag in [('^','sup'),('_','sub')]:
        s=re.sub(re.escape(key)+r'\{([^{}]+)\}',rf'<{tag}>\1</{tag}>',s)
    for chars,basic,tag in [('⁰¹²³⁴⁵⁶⁷⁸⁹⁻ᵃᵇᶜᵈⁱʲᵏᵖʳˢᵗᵛ','0123456789−abcdijkprstv','sup'),('₀₁₂₃₄₅₆₇₈₉ₐₕᵢⱼₖᵤₓᵧ','0123456789ahijkuxy','sub')]:
        table=str.maketrans(chars,basic)
        s=re.sub('['+chars+']+',lambda m:'<'+tag+'>'+m[0].translate(table)+'</'+tag+'>',s)
    return re.sub(r'\[(\d+)(?=,|\])',r'[<a href="#ref-\1">\1</a>',s)
group=''
for i,line in enumerate(lines):
    key,_,body=line.partition(' ')
    g={'-':'ul','>':'pre'}.get(key,'')
    if g!=group:
        if group:out.append('</'+group+'>')
        if g:out.append('<'+g+'>')
        group=g
    if key=='##' and body=='Abstract':
        out.append('<details><summary>Contents</summary><nav>'+''.join(f'<a href="#s{j}">{escape(v[3:])}</a>' for j,v in enumerate(lines) if v.startswith('## '))+'</nav></details>')
    if key in ['#','##','###']:
        n=len(key)
        out.append(f'<h{n} id="s{i}">{fmt(body)}</h{n}>')
    elif key=='>':out.append(escape(body))
    elif key=='-':out.append('<li>'+fmt(body)+'</li>')
    elif key=='!':out.append('<aside>'+fmt(body)+'</aside>')
    elif key in ['@','=']:out.append('<p class="'+('eq' if key=='=' else 'meta')+'">'+fmt(body)+'</p>')
    elif re.fullmatch(r'\[\d+\]',key):
        ref=re.sub(r'(https://\S+|doi:\S+)\.$',lambda m:'<a href="'+m[1].replace('doi:','https://doi.org/')+'">'+m[1]+'</a>.',escape(body))
        out.append(f'<p class="ref" id="ref-{key[1:-1]}">{key} {ref}</p>')
    else:out.append('<p>'+fmt(line)+'</p>')
out.append('</main></body></html>')
(root/'Projected-Census-v2.html').write_text('\n'.join(out),encoding='utf8',newline='\n')

