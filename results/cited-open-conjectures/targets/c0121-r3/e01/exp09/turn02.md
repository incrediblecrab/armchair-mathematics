```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd
import sympy as sp

# Independent Ptolemy expansion, in the order (a,b,c,d,h,e,f).
zero = (0,)*7
one = {zero: 1}
T = [(0,2),(2,5),(5,7),(0,7),(0,5),(2,4),(7,9)]
P = {(i,i+1): one for i in range(9)} | {(0,9): one}
for j, arc in enumerate(T):
    P[arc] = {tuple(int(i == j) for i in range(7)): 1}

def mul(F, G):
    H = defaultdict(int)
    for x, v in F.items():
        for y, w in G.items():
            H[tuple(a+b for a,b in zip(x,y))] += v*w
    return H

def ptolemy(i,j,k,l):
    # The known crossing diagonal is ik; solve for jl.
    ((shift, unit),) = P[i,k].items()
    assert unit == 1
    H = Counter(mul(P[i,j],P[k,l]))
    H.update(mul(P[i,l],P[j,k]))
    P[j,l] = {tuple(x-y for x,y in zip(alpha,shift)): v
              for alpha,v in H.items()}

def solve_ik(i,j,k,l):
    ((shift, unit),) = P[j,l].items()
    assert unit == 1
    H = Counter(mul(P[i,j],P[k,l]))
    H.update(mul(P[i,l],P[j,k]))
    P[i,k] = {tuple(x-y for x,y in zip(alpha,shift)): v
              for alpha,v in H.items()}

ptolemy(2,3,4,5)         # 35
solve_ik(0,7,8,9)        # 08
ptolemy(0,2,5,7)         # 27
solve_ik(2,5,6,7)        # 26
ptolemy(2,3,5,6)         # 36
ptolemy(0,1,2,7)         # 17
ptolemy(0,1,7,8)         # 18
solve_ik(0,2,3,5)        # 03
ptolemy(2,3,5,7)         # 37
ptolemy(0,3,7,8)         # 38

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def from_formula(r,s,t):
    out = defaultdict(int)
    for i,j,l in product(range(r+1),range(s+1),range(t+1)):
        m = i+j+l
        for I in range(i+l,r+t+1):
            for J in range(j+l,s+t+1):
                W = (C(r,i)*C(s,j)*C(t,l)*C(r+t-i-l,I-i-l)
                     *C(s+t-j-l,J-j-l))
                for u,v in product(range(i+1),range(j+1)):
                    H = W*C(i,u)*C(j,v)
                    for b,d in product(range(I+1),range(J+1)):
                        alpha = (I-m, m-v+b-r-t, J-m, m-u+d-s-t,
                                 t-I-J+u+v, -I, -J)
                        out[alpha] += H*C(I,b)*C(J,d)
    return out

z = sp.Symbol("z")
@cache
def negrooted(seq):
    # Leading and trailing zeros are removed by the caller.
    if len(seq) < 3:
        return True
    p = sp.Poly.from_list(list(reversed(seq)),z).sqf_part()
    return p.count_roots(-sp.oo,0) == p.degree()

for r,s,t in [(1,1,1),(1,3,2),(2,2,2)]:
    F = one
    for arc, power in zip([(3,6),(1,8),(3,8)],(r,s,t)):
        for _ in range(power):
            F = mul(F,P[arc])
    assert F == from_formula(r,s,t)
    metrics = []
    for axis in range(7):
        fibers = defaultdict(dict)
        for alpha,w in F.items():
            fibers[alpha[:axis]+alpha[axis+1:]][alpha[axis]] = w
        long_count = max_degree = 0
        for key,row in fibers.items():
            lo,hi = min(row),max(row)
            if hi-lo < 2:
                continue
            long_count += 1
            max_degree = max(max_degree,hi-lo)
            seq = tuple(row.get(k,0) for k in range(lo,hi+1))
            g = gcd(*seq)
            primitive = tuple(x//g for x in seq)
            if not negrooted(min(primitive,primitive[::-1])):
                print("not real-rooted:",(r,s,t),axis,key,lo,seq,flush=True)
                raise SystemExit
        metrics.append((len(fibers),long_count,max_degree))
    print("powers", (r,s,t), "matching Laurent coefficients", len(F),
          "per axis (nonempty, span>=2, max span or 0):",metrics,flush=True)
print("All tested slice polynomials have only real nonpositive roots;",
      negrooted.cache_info(),flush=True)
```
