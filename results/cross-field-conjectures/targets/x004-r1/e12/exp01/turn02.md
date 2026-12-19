```python
import sys, pathlib, ctypes.util, shutil, importlib.util
from collections import Counter
work = pathlib.Path("irr10-qm8btnba").resolve()
sys.path.insert(0,str(work))
import shapes as H

print("Native solvers/libraries",
      {x:ctypes.util.find_library(x) for x in ("z3","cvc5","gmp","ppl","glpk")},
      {x:shutil.which(x) for x in ("z3","cvc5","g++","minisat","cbc","soplex")})
print("Other modules",
      {x:bool(importlib.util.find_spec(x)) for x in ("swiglpk","cvc5","pysat.pb","numba")})

def components(w):
    cuts = sorted(set(w))
    return 1+sum(y>x+1 for x,y in zip(cuts,cuts[1:]))
def labels(w):
    p=H.I
    z=[]
    for k in w:
        z.append(tuple(sorted(p[k:k+2])))
        p=H.swap(p,k)
    return z

for n in (2,4):
    types=Counter()
    for s in H.schedules(n):
        for a,b in H.shapes(s):
            types[(len(set(labels(a))),len(set(labels(b))),components(a),components(b))]+=1
    print("split",n,10-n,"(distinct pair counts, connected cut-block counts):",sorted(types.items()))

# Validate the necessary residual-set test directly on every six-item
# report pair up to relabeling, including both movers and all cuts.
from itertools import permutations
def rr(p,q):
    used=set()
    out=[]
    for i in range(len(p)):
        r=(p,q)[i%2]
        x=next(x for x in r if x not in used)
        used.add(x);out.append(x)
    return out
checked=changed=0
for q in permutations(range(6)):
    p=tuple(range(6))
    original=rr(p,q)
    for i,(r,o) in enumerate(((p,q),(q,p))):
        for k in range(5):
            alt=H.swap(r,k)
            new=rr(alt,o) if i==0 else rr(o,alt)
            checked+=1
            if set(new[::2])==set(original[::2]): continue
            changed+=1
            d=next(t for t in range(6) if new[t]!=original[t])
            a,b=r[k:k+2]
            before=set(r[:k])|set(o[:min(o.index(a),o.index(b))])
            assert before==set(original[:d]) and d%2==i
print("Exact residual check:",checked,"cuts,",changed,"allocation changes")
```
