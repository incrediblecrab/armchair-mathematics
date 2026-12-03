```python
from functools import lru_cache
from math import comb, isqrt
from collections import Counter
import sympy as sp

# An all-k consequence of the exact deletion test for cubic branch vertices.
# A nonbridge incident to no direct leaf support has, at each end, one
# remaining cycle neighbor of degree 3 and another neighbor of degree >=2.
s = sp.sqrt
w = 1/s(2) - 1/s(3)
a = 1 - 1/s(2)
delta = sp.simplify(-sp.Rational(1,3) + 2*w*(1/s(2)+1/s(3)))
assert delta == 0
# Thus all e nonbridges must be covered by direct leaf supports: e <= 2p.
# In each nonbridge component of order v>=3, e_i <= 2(v-1), by simplicity
# for v=3 and maximum degree 3 for v>=4. Hence e>=2c, and p>=c>=5.
# The handshake identity gives b=2c+p-2 <= 3p-2. Even ignoring negative
# direct-edge corrections this yields S <= p*(9*w^2+a^2+2*a*w) < p/2.
coef = sp.expand(9*w*w + a*a + 2*a*w)
assert (coef-sp.Rational(1,2)).is_negative
print("cubic at arbitrary k: exact deletion upper bound", delta,
      "; S/p <=", coef, "< 1/2; p>=5 implies S<p-2", flush=True)

# Exhaust fixed cycle ranks without a kernel-edge cutoff. All rounded
# comparisons below use lower bounds on the quantity that must be < c+1.
M = 10**12
Q = M*M

@lru_cache(None)
def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

@lru_cache(None)
def T(d):
    return isqrt(2*d*Q)-2*M

i2 = inv(2)[0]
leafcoef = 2*M - (isqrt(2*Q)+1)
w3 = i2-inv(3)[1]

@lru_cache(None)
def capacity(b,j,D):
    # Upper bound on cycle rank with <= b vertices and <= j forest edges
    # in the nontrivial nonbridge components.
    return max([0] + [
        min(comb(v,2),v*D//2)-v+1 + capacity(b-v,j-v+1,D)
        for v in range(3,min(b,j+1)+1)
    ])

@lru_cache(None)
def min_edges(b,c,D):
    for j in range(2,b):
        if capacity(b,j,D) >= c:
            return c+j
    return None

def profiles(n, total, lo, hi):
    if n == 1:
        if lo <= total <= hi:
            yield (total,)
        return
    for d in range(max(lo,total-(n-1)*hi), min(hi,total//n)+1):
        for rest in profiles(n-1,total-d,d,hi):
            yield (d,)+rest

def correction(ds,e):
    b = len(ds)
    ws = [i2-inv(d)[1] for d in ds]
    pairs = sorted(ws[i]*ws[j] for i in range(b) for j in range(i))
    stub = [x for x,d in zip(ws,ds) for _ in range(min(b-1,d))][:2*e]
    if len(stub) < 2*e:
        return None
    local = sorted(ws[i]*ws[j] for i in range(b)
                   for j in [j for j in range(b) if j != i][:ds[i]])
    return max(2*sum(pairs[:e]),
               2*sum(stub[i]*stub[-1-i] for i in range(e)),
               sum(local[:2*e]))

for c in range(5,21):
    rhs = (c+1)*Q
    stat = Counter()
    ceiling = None
    remaining = []
    # Necessary: T_total + (2-sqrt(2))*sum_leaf 1/sqrt(d_neighbor)
    # + direct branch-edge correction + max(Delta-p,0) < c+1.
    # This combines S > max(p,Delta)-2 with its exact degree expansion.
    for b in range(5,(c+1)*M//T(3)+1):
        if b+c-1 > comb(b,2):
            continue
        # At most b leaves are direct; all other leaf neighbors have degree 2.
        pmax = b + ((c+1)*M-b*T(3))//(isqrt(2*Q)-M)
        for p in range(max(0,b+2-2*c),pmax+1):
            k = b+c+p-1
            X = p+2*c-2-b  # sum of branch degrees in excess of 3
            q = min(b,p)
            for D in range(3+(X+b-1)//b, min(3+X,b-1+p)+1):
                e = min_edges(b,c,D)
                if e is None:
                    continue
                # At fixed sum and degree cap, concavity minimizes T by
                # concentrating excess at D, with at most one interior degree.
                full, rem = divmod(X,D-3) if D>3 else (0,0)
                tm = full*T(D) + (b-full)*T(3)
                if rem:
                    tm += T(3+rem)-T(3)
                # Jensen on the q highest degrees; their sum is <= 3q+X.
                il = isqrt(Q*q//min(q*D,3*q+X)) if q else 0
                lp = leafcoef*(q*il+(p-q)*i2)
                if (tm+max(0,D-p)*M)*M + lp + 2*e*w3*w3 >= rhs:
                    continue
                if ceiling is None or k>ceiling[0]:
                    ceiling = (k,b,p,D)
                if k<36:
                    continue
                stat["projected triples k>=36"] += 1
                if c>14:
                    continue
                for tail in profiles(b-1,3*b+X-D,3,D):
                    ds = tail+(D,)
                    if sum(max(0,d-b+1) for d in ds)>p:
                        continue
                    stat["profiles checked"] += 1
                    ilsum = (p-q)*i2 + (sum(inv(d)[0] for d in ds[-q:]) if q else 0)
                    base = (sum(T(d) for d in ds)+max(0,D-p)*M)*M + leafcoef*ilsum
                    if base + 2*e*w3*w3 >= rhs:
                        continue
                    corr = correction(ds,e)
                    if corr is None or base+corr >= rhs:
                        continue
                    stat["profiles left"] += 1
                    if len(remaining)<2:
                        remaining.append((k,ds,p,c))
    print("c",c,"projected ceiling (k,b,p,Delta)",ceiling,dict(stat),
          "first remaining profiles" if c<=14 else "projection only",
          remaining,flush=True)
```
