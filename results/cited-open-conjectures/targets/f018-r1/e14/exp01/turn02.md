```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from shutil import which

@lru_cache(None)
def bc(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def union_weights(a,b):
    return tuple((u,bc(u,a)*bc(a,a+b-u)) for u in range(max(a,b),a+b+1))

@lru_cache(None)
def newton(J,par,k):
    values = []
    for v in range(J+1):
        a = 1
        for t in range(k):
            a *= v-t
        for t in range(k,J):
            a *= v+par+1+t
        values.append(a)
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return tuple(out)

def check35(m,n,B,C,d3,d5,i,b5):
    gamma = m+n+d3
    rows = [Counter() for _ in range(3)]
    # Keys (f,a,b) multiply binom(F,f) binom(A,alpha-6+a)
    # binom(T4,beta-m-n+i-C+b), with i the center in all three.
    for p,q,r in product(range(m+1),range(B+1),range(C+1)):
        f = 6-p-q-r
        outer = bc(m,p)*bc(B,q)*bc(C,r)
        for j,v in product(range(q+r+1),range(f+1)):
            J = j+v
            z = gamma-p-J
            c = outer*bc(q+r,j)*bc(f,v)*bc(n,z)
            if not c:
                continue
            assert J >= d3 and f-v >= d5
            for idx,o in enumerate((-1,0,1)):
                w = c*bc(J-d3,i+o-z)*bc(f-v-d5,b5+o)
                if not w:
                    continue
                for x in range(p+r+1):
                    for t in range(x+1):
                        rows[idx][f,p+r-x,p+r-t+o] += w*bc(p+r,x)*bc(x,t)
    if not rows[0] or not rows[2]:
        return
    yield ("endpoint_slots",1)
    fibers = defaultdict(Counter)
    for left,right,sgn in ((1,1,1),(0,2,-1)):
        for (f,a,b),c in rows[left].items():
            for (g,h,j),v in rows[right].items():
                D = abs(a-h)//2,abs(b-j)//2
                for u,w in union_weights(f,g):
                    fibers[u,a+h,b+j][D] += sgn*c*v*w
    for (u,s,t),weights in fibers.items():
        W = {d:w for d,w in weights.items() if w}
        if not W:
            continue
        yield ("nonzero_fibers",1)
        if min(W.values()) < 0:
            yield ("raw_mixed_or_negative",1)
        J = max(a for a,b in W)
        H = max(b for a,b in W)
        pol = Counter()
        for (a,b),c in W.items():
            for x,P in enumerate(newton(J,s%2,a)):
                for y,Q in enumerate(newton(H,t%2,b)):
                    pol[x,y] += c*P*Q
        for k,w in pol.items():
            if w < 0:
                yield ("negative_basis",1)
                yield ("obstruction",(u,s,t,W,k,w,rows))
            if w > 0:
                yield ("positive_basis",1)

totals = Counter()
profiles = defaultdict(Counter)
first = None
for d3,d5 in product(range(1,5),repeat=2):
    N = 6-d3-d5
    for m in range(N+1):
        for n in range(N-m+1):
            if m+n < 2:
                continue
            for B in range(N-m-n+1):
                C = N-m-n-B
                for i,b5 in product(range(1,m+n),range(1,6-d5)):
                    totals["tested"] += 1
                    prof = profiles[d3,d5]
                    prof["tested"] += 1
                    for k,v in check35(m,n,B,C,d3,d5,i,b5):
                        if k == "obstruction":
                            if first is None:
                                first = (m,n,B,C,d3,d5,i,b5,v)
                        else:
                            totals[k] += v
                            prof[k] += v
print("K=6 negative pools {3,5}, nonnegative symbolic T4; F,A unbounded")
print(dict(totals))
print("d3,d5 -> (slots, nonempty endpoints, negative basis)")
print({k:(v['tested'],v['endpoint_slots'],v['negative_basis']) for k,v in profiles.items()})
print("first basis obstruction (not a counterexample):",first)
print("available compiler for larger grouped determinants:",which("g++"),which("clang++"))
```
