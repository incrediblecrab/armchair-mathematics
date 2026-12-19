```python
from pathlib import Path
import sys, time
work = Path("mixed4_h2uhnb1d").resolve()
sys.path.insert(0, str(work))
(work/"encode.py").write_text(r'''
from plan import *
from pathlib import Path

def encode(n,k,folder):
    pairs=grid(n)
    wanted=set(pairs)
    sample=max(pairs,key=lambda ab:D(*ab,k))
    needed,_,_=plan(pairs)
    nodes=[(a,b) for a in sorted(needed,key=lambda a:(sum(a),tuple(-h for h in a)))
           for b in sorted(needed[a])]
    ix={ab:i for i,ab in enumerate(nodes)}
    factors=[]; ids={}; norms=[]
    def weight(c):
        f=tuple(sorted((j,e) for j,e in c.items() if e))
        if f not in ids:
            assert all(e>0 for j,e in f)
            ids[f]=len(factors); factors.append(f); norms.append(norm(dict(f)))
        return ids[f]
    one=weight({})
    assert one==0
    data=[]; bound=1
    for i,(a,b) in enumerate(nodes):
        flag=int((a,b) in wanted)+int((a,b)==sample)
        if a==b:
            h=weight(hook(a,k))
            data.append([flag,D(a,b,k),h,-1])
            bound=max(bound,1+norms[h])
            continue
        x,r,ys=out(a)
        den,ws=weights(a,k)
        d=weight(den); w=weight(ws[0])
        pos=[(ix[x,z],weight(hl(b,z))) for z in down(b,r) if above(z,x)]
        neg=[(ix[y,b],weight(v)) for y,v in zip(ys,ws[1:]) if above(b,y)]
        assert all(j<i for j,h in pos+neg)
        bound=max(bound,norms[d]+norms[w]*sum(norms[h] for j,h in pos)+sum(norms[h] for j,h in neg))
        data.append([flag,D(a,b,k),d,w,len(pos),len(neg)]+[v for e in pos+neg for v in e])
    stem=Path(folder)/f'g{n}_{k}'
    with stem.with_suffix('.dat').open('w') as f:
        print(len(nodes),len(factors),max((j for v in factors for j,e in v),default=1),bound.bit_length(),file=f)
        for v in factors: print(len(v),*(w for pair in v for w in pair),file=f)
        for v in data: print(*v,file=f)
    stem.with_suffix('.ids').write_text('\n'.join(' '.join(map(str,a+b)) for a,b in nodes))
    return (len(nodes),len(factors),bound.bit_length(),sample,ix[sample])
''')
from encode import encode
for n in (32,36):
    for k in (2,3):
        start=time.monotonic()
        print(n,k,encode(n,k,work),"seconds",round(time.monotonic()-start,2),flush=True)
```
