```python
from pathlib import Path
from collections import Counter
exec((Path("/tmp/vamos_skew_4t6y1tky")/"core.py").read_text())
def elems(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
def members(mask): return [elems(s) for s in var if bit[s]&mask]
dist=Counter()
representatives={}
for x in skeletons():
    a,b,n=stats(x)
    assert n==a*b
    if b<3: continue
    bt=[s for s in planes if sub(B,s) and x&bit[s]]
    ls=[s for s in lines if s in bit and x&bit[s]]
    idx=a,b,n,len(bt),len([s for s in ls if through(B,s)])
    dist[idx]+=1
    representatives[idx]=(members(x&el),[elems(s) for s in bt],members(x&ea),members(x&eb))
for k,count in sorted(dist.items()):
    print(k,count,representatives[k])
```

