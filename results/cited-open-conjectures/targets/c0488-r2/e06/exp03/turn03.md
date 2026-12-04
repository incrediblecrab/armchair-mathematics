```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from sympy import Poly, symbols

# The translate count rules out the prescribed W. Check whether cancellations
# give a larger vanishing space on the actual reduced points in the closest cases.
t = symbols("t")
T = Poly(t, t, modulus=101)
one = T**0
base = ((0,0),(1,0),(0,1))
extra = sorted(set(product(range(4), repeat=2)) - set(base))

@lru_cache(None)
def legs(P):
    for x,y in P:
        us = [a-x for a,b in P if b == y and a != x]
        vs = [b-y for a,b in P if a == x and b != y]
        if us and vs:
            return us[0], vs[0]

def mixed(P,Q):
    w,h = legs(P)
    u,v = legs(Q)
    a,b = abs(w*v),abs(h*u)
    return max(a,b) if w*u > 0 and h*v > 0 else a+b

@lru_cache(None)
def equation(P, coeff):
    w = max(x for x,y in P)
    N = -sum((c*T**y for (x,y),c in zip(P,coeff) if x == 0), 0*one)
    B = sum((c*T**y for (x,y),c in zip(P,coeff) if x == w), 0*one)
    return w,N,B  # s^w = N(t)/B(t); if either side's N or B vanishes, no torus fiber.

@lru_cache(None)
def power(p,i):
    return p**i

from math import gcd
@lru_cache(None)
def quotient(P,Q):
    w,N,B = equation(P,(1,1,1))
    z,L,E = equation(Q,(1,2,3))
    k = gcd(w,z)
    u,v = w//k,z//k
    H = power(N,v)*power(E,u) - power(L,u)*power(B,v)
    if H.is_zero:
        return None
    # Distinct t values, omitting 0 and every zero/pole of either ratio.
    R = one
    for factor, multiplicity in H.sqf_list()[1]:
        R *= factor
    bad = T*N*B*L*E
    R = R.exquo(R.gcd(bad)).monic()
    return k,u,v,N,B,L,E,R

def rank101(rows):
    a = np.array(rows, dtype=np.int64) % 101
    r = 0
    for j in range(a.shape[1]):
        hits = np.flatnonzero(a[r:,j])
        if not len(hits):
            continue
        i = r+int(hits[0])
        a[[i,r]] = a[[r,i]]
        a[r] = a[r]*pow(int(a[r,j]),-1,101)%101
        a[r+1:] = (a[r+1:] - a[r+1:,j:j+1]*a[r])%101
        r += 1
        if r == len(a):
            break
    return r

def full_rank(D,data):
    k,u,v,N,B,L,E,R = data
    groups = defaultdict(list)
    for x,y in D:
        m,r = divmod(x,k)
        a = (m*pow(u,-1,v)) % v if v > 1 else 0
        b = (m-u*a)//v
        assert u*a+v*b == m
        groups[r].append((a,b,y))
    total = 0
    for cols in groups.values():
        aa,bb,_ = zip(*cols)
        amin,amax,bmin,bmax = min(aa),max(aa),min(bb),max(bb)
        rows = []
        for a,b,y in cols:
            # Drop the common s^r and clear a common invertible denominator.
            C = (power(N,a-amin)*power(B,amax-a)*
                 power(L,b-bmin)*power(E,bmax-b)*power(T,y)).rem(R)
            row = [0]*R.degree()
            for (j,),c in C.terms():
                row[j] = int(c)
            rows.append(row)
        total += rank101(rows)
    return total

counts, by_ub, by_dim = Counter(), defaultdict(Counter), Counter()
best, survivors = None, []
for Z in combinations(extra,2):
    A = base+Z
    D = sorted({(sum(x for x,y in f),sum(y for x,y in f))
                for f in combinations_with_replacement(A,4)})
    pl = Counter()
    ys,xs = defaultdict(list),defaultdict(list)
    for x,y in D:
        ys[x].append(y)
        xs[y].append(x)
    for x,y in D:
        for i in xs[y]:
            for j in ys[x]:
                if i == x or j == y:
                    continue
                a,b = min(x,i),min(y,j)
                P = tuple(sorted((u-a,v-b) for u,v in ((x,y),(i,y),(x,j))))
                pl[P] += 1
    for P,Q in combinations_with_replacement(sorted(pl),2):
        ub = 70-len(D)+pl[P]+pl[Q]
        if ub < 16:
            continue
        M = mixed(P,Q)
        if M <= 100:
            continue
        counts["screened"] += 1
        data = quotient(P,Q)
        if data is None:
            counts["positive-dimensional torus base"] += 1
            continue
        n = data[0]*data[-1].degree()
        assert n <= M
        if n <= 100:
            by_ub[ub]["reduced degree <=100"] += 1
            continue
        dim = 70-full_rank(D,data)
        assert dim >= ub  # all translate rows were independent in turn 1
        by_ub[ub][dim] += 1
        by_dim[dim] += 1
        witness = (Z,P,Q,M,n,len(D),ub,dim)
        if best is None or (dim,n) > best[:2]:
            best = (dim,n,witness)
        if dim >= 20:
            survivors.append(witness)
print("screen:",dict(counts))
print("translate dimension -> reduced full-kernel dimensions or degree discard:",
      {u:dict(c) for u,c in sorted(by_ub.items())})
print("full dimensions when reduced degree >100:",sorted(by_dim.items()))
print("best (dim,n,(extra,P,Q,mixed,n,|D|,translate dim,full dim)):",best)
print("survivors:",len(survivors),survivors[:16])
```
