```python
from fractions import Fraction as Q
from functools import reduce
from itertools import permutations
from math import lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def cells(n):
    N = 1 << n
    spaces = {(0,)}
    result = []
    while spaces:
        nxt = set()
        for H in spaces:
            seen = set()
            for a in range(N):
                if a in seen: continue
                B = tuple(sorted(x ^ a for x in H))
                seen.update(B)
                s = sum(n - 2*x.bit_count() for x in B)
                assert s % len(B) == 0
                result.append((sum(1 << x for x in B), B, s*s//len(B)))
                if a: nxt.add(tuple(sorted(H+B)))
        spaces = nxt
    return result

def solve(n, f, cs):
    N = 1 << n
    cols = [(B,c) for m,B,c in cs if m & f in (0,m)]
    A = np.zeros((N, len(cols)),dtype=int)
    C = np.array([c for B,c in cols],dtype=int)
    for i,(B,c) in enumerate(cols): A[list(B),i] = 1
    r = linprog(C,A_eq=A,b_eq=np.ones(N),bounds=(0,None),method="highs")
    assert r.success
    def ints(v):
        q = [Q(float(x)).limit_denominator(100000) for x in v]
        d = lcm(*(x.denominator for x in q))
        return np.array([int(x*d) for x in q],dtype=object),d
    u,du = ints(r.x)
    y,dy = ints(r.eqlin.marginals)
    assert min(u)>=0 and all(A@u == du) and all(y@A <= dy*C)
    v = Q(int(C@u),du*N)
    assert v == Q(int(sum(y)),dy*N)
    return v, tuple(Q(int(z),dy) for z in y)

def coeff(n,f,s):
    return sum((1-2*(f>>x&1))*(1-2*((s&x).bit_count()%2)) for x in range(1<<n))
def degree(n,f):
    return max((s.bit_count() for s in range(1<<n) if coeff(n,f,s)),default=0)

n=4; N=1<<n; FULL=(1<<N)-1
cs=cells(n)
maps=[[sum(((x>>i)&1)<<p[i] for i in range(n)) for x in range(N)]
      for p in permutations(range(n))]
def orbit(f):
    for p in maps:
        yield sum((f>>x&1)<<p[x] for x in range(N))
        yield FULL^sum((f>>x&1)<<(N-1-p[x]) for x in range(N))
seen=set(); counts=Counter(); dist=Counter(); worst={}; bad=[]; num=0
for f in range(FULL+1):
    if coeff(n,f,N-1) or min(coeff(n,f,1<<i) for i in range(n))<0: continue
    num+=1
    if f in seen: continue
    seen.update(orbit(f))
    d=degree(n,f)
    v,y=solve(n,f,cs)
    counts[d]+=1
    dist[d,v]+=1
    if d not in worst or v>worst[d][0]: worst[d]=(v,hex(f),y)
    if v>d: bad.append((d,v,hex(f)))
print("cells/aligned",len(cs),num,"orbit counts",counts)
print("optimum histogram",sorted(dist.items()))
print("max with mask and dual",worst)
print("violations",bad[:10],"total",len(bad))
```
