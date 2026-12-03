```python
from pathlib import Path
import sys
work = Path("/tmp/p6_traces_rcrkr5ry")
sys.path.insert(0,str(work))
from engine import *
from collections import Counter
from time import monotonic

root_source = r'''
from engine import *

def ordered_key(S):
    cols = {}
    for i,s in enumerate(S):
        for a in bits(s):
            cols[a] = cols.get(a,0) | (1<<i)
    return tuple(sorted(cols.values()))

def from_key(key,n):
    return tuple(mask(a for a,col in enumerate(key) if col & (1<<i)) for i in range(n))

def edgecycle_key(S):
    e,f,*R = S
    m = len(R)
    return min(ordered_key((a,b)+tuple(R[(i+d*j)%m] for j in range(m)))
               for a,b in [(e,f),(f,e)] for i in range(m) for d in (-1,1))

def roots(m):
    states = [clique(2)]
    for i in range(m):
        seen = {}
        for S in states:
            u = reduce(or_, S).bit_length()
            for c in combinations(range(u+1),3):
                t = mask(c)
                if not t&S[0] or not t&S[1] or t in S:
                    continue
                if any((not(t&s)) != (j==i-1 or (i==m-1 and j==0))
                       for j,s in enumerate(S[2:])):
                    continue
                Q = S+(t,)
                k = ordered_key(Q) if i+1<m else edgecycle_key(Q)
                if k not in seen:
                    seen[k] = from_key(k,len(Q))
        states = list(seen.values())
    return sorted(states,key=lambda S:(reduce(or_,S).bit_count(),S))

def blockers(g,F):
    candidates = sorted(set(v for v in F if not v & g.seed),
                        key=lambda v:(v.bit_count(),v))
    return candidates

def desc(S):
    return [tuple(bits(s)) for s in S]
'''
(work/"roots.py").write_text(root_source)
from roots import *
import json
allroots = {m:roots(m) for m in (4,5,6)}
(work/"roots.json").write_text(json.dumps(allroots))
for m,rr in allroots.items():
    hist,pruned,choices = Counter(),Counter(),[]
    start = monotonic()
    for i,S in enumerate(rr):
        g = Game(S)
        F,h = g.solve()
        bl = blockers(g,F)
        nlabels = g.U.bit_count()
        if not all(F):
            pruned[nlabels]+=1
        else:
            size = bl[0].bit_count() if bl else None
            hist[nlabels,size]+=1
            if bl:
                choices.append((size,i,nlabels,[g.T[j].bit_count() for j in bits(bl[0])]))
    print("C",m,"roots",len(rr),"pruned by labels",sorted(pruned.items()),
          "surviving histogram (labels, small fiber size):",sorted(hist.items()),
          "examples of split sizes (size,id,labels,trace lengths)",sorted(choices)[:5],
          "seconds",round(monotonic()-start,2),flush=True)
```
