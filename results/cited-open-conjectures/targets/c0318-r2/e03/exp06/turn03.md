```python
from pathlib import Path
from time import monotonic
from tempfile import NamedTemporaryFile

exec(Path("/tmp/kalai-endpoints-zifoz909.py").read_text())

variant = r'''
def tip_palette(p,q,endpoint_ears=False,bridges=True):
    n,v,B=labels(8,0,4,p,q)
    D=[(v[(i-1)%8],v[(i+1)%8]) for i in range(8)]
    marked=[v[i] for i in (0,1,4,5)]
    D += [(a,b) for i,a in enumerate(marked) for b in marked[i+1:]]
    ends=lambda b: sorted({b[0],b[-1]})
    tips=ends(B[0])+ends(B[4])
    for c in tips+(marked if endpoint_ears else []):
        D.append(((c-1)%n,(c+1)%n))
    if bridges:
        D.extend((a,b) for a in ends(B[0]) for b in ends(B[4]))
    D=list(dict.fromkeys(tuple(sorted(e)) for e in D))
    assert q>=4
    h=B[4][1]  # No tip ear changes when a vertex is added between tips 2 and 3.
    return n,D,h
'''
with NamedTemporaryFile('w',prefix='kalai-tips-',suffix='.py',delete=False) as f:
    f.write(variant)
    print("Palette helper:",f.name,flush=True)
exec(variant)

start=monotonic()
for p,endpoint_ears,budget in [(1,True,33),(2,False,32),(3,False,32),
                               (4,False,32),(5,False,32),(6,False,32),
                               (2,True,36)]:
    if monotonic()-start>252:
        break
    q=4
    n,D,h=tip_palette(p,q,endpoint_ears)
    check(('octagon-tips-and-bridges',p,'endpoint ears',endpoint_ears),
          n,D,h,budget)
```
