```python
from pathlib import Path
from itertools import product
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

src = r'''
from itertools import product
from functools import lru_cache
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

@lru_cache(None)
def projected(a,L):
    out=[]
    for s,t,u in product(range(min(18,L)+1),repeat=3):
        r=L-s-t-u
        if not 0<=r<=27 or (s+u)%8 or (t+u)%8: continue
        for c in range(max(0,r-18),min(9,r)+1):
            for b in range(max(0,r-c-9),min(9,r-c)+1):
                for d in range(max(0,s-9),min(9,s)+1):
                    for e in range(max(0,t-9),min(9,t)+1):
                        lo=max(0,u-9)
                        for g in range(lo+(-b-a*c-d-e-lo)%8,min(u,9)+1,8):
                            out.append((r-b-c,b,c,s-d,d,t-e,e,u-g,g))
    return out

@lru_cache(None)
def local(m):
    f=[1]+[0]*sum(m)
    for t,count in enumerate(m):
        for _ in range(count):
            for j in range(len(f)-1,0,-1):
                f[j] |= sum(1<<(x^t) for x in range(4) if (f[j-1]>>x)&1)
    return tuple(f)

piles=[m for m in product(range(8),repeat=4)
       if sum(v>=2 for v in m)<=1 and (sum(m)<8 or not(local(m)[8]&1))]
assert max(map(sum,piles))==9
def cap(i,h):
    assert 1<=h<=9
    return 9*i+h
@lru_cache(None)
def base(a):
    cs=[[-cap(i,h+1),cap(i,h)] for i in range(9) for h in range(1,9)]
    cs.append([cap(2,1)])
    enc=CardEnc.atleast(list(range(1,82)),47,top_id=81,encoding=EncType.cardnetwrk)
    cs+=enc.clauses
    # min population guaranteeing local zero XOR at this even length.
    threshold={h:1+max([sum(m) for m in piles if h>sum(m) or not (local(m)[h]&1)],default=-1)
               for h in (2,4,6,8)}
    for L in (8,24):
        for w in projected(a,L):
            if all(not h or (h in threshold and threshold[h]<=9) for h in w):
                cs.append([-cap(k,threshold[h]) for k,h in enumerate(w) if h])
    return cs
def pairclauses(a,i,j):
    return [[-cap(k,h+int(k in (i,j))) for k,h in enumerate(w) if h]
            for L in (8,24) for w in projected(a,L) if 0<w[i]<9 and 0<w[j]<9]
def pop(model):
    m=set(model)
    return tuple(sum(cap(i,h) in m for h in range(1,10)) for i in range(9))
'''
Path('gx47v2.py').write_text(src)
exec(src)
for a in (2,3,4):
    print("a",a,"complete counts",[(L,len(projected(a,L))) for L in (8,24)],flush=True)
    for i,j in [(0,1),(0,2),(1,2),(2,3),(3,4),(3,5),(3,8)]:
        cs=base(a)+[[cap(i,2)],[cap(j,2)]]+pairclauses(a,i,j)
        start=monotonic()
        with Solver(name='cadical195',bootstrap_with=cs) as sl:
            sl.conf_budget(18000)
            res=sl.solve_limited()
            print((i,j),("SAT",pop(sl.get_model())) if res else ("UNSAT" if res is False else "budget"),
                  round(monotonic()-start,2),flush=True)
```
