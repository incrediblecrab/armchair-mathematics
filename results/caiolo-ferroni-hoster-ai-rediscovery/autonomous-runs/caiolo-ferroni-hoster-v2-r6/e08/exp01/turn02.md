```python
from collections import Counter
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

# Refine permutations by their first letter, with isolated descents and no final descent.
# Keys (k,j) record k descents and j inversions. Removing first letter i+1 removes i inversions.
F, U = [Counter({(0, 0): 1})], [Counter()]
E = {1: F[0]}
for r in range(2, 15):
    FF, UU = [], []
    for i in range(r):
        asc, desc = Counter(), Counter()
        for h in range(r-1):
            if h >= i:
                for (k,j), v in F[h].items():
                    asc[k, j+i] += v
            else:
                for (k,j), v in U[h].items():
                    desc[k+1, j+i] += v
        FF.append(asc + desc)
        UU.append(asc)
    F, U = FF, UU
    E[r] = sum(F, Counter())
    assert all(j >= k for k,j in E[r])
    assert [E[r][k,k] for k in range((r-1)//2+1)] == [
        comb(r-1-k,k) for k in range((r-1)//2+1)]
    if r >= 4:
        # Coefficients surviving at positive z-degree on the sparse boundary, y=qz.
        assert [E[r][k,k]-E[r-1][k,k] for k in range(1,(r-1)//2+1)] == [
            comb(r-2-k,k-1) for k in range(1,(r-1)//2+1)]
        assert E[r][1,1]-E[r-1][1,1] == 1

@cache
def ambient_gamma(r,q):
    a = [0]*((r-1)//2+1)
    for (k,j),v in E[r].items():
        a[k] += v*q**(comb(r,2)-j)
    return a

@cache
def gb(a,b,q):
    if b == 0 or a == b:
        return 1
    return gb(a-1,b-1,q) + q**b*gb(a-1,b,q)

@cache
def ambient_flags(r,q):
    f = []
    for mask in range(1 << (r-1)):
        prev, count = 0, 1
        for j in range(1,r):
            if mask & (1 << (j-1)):
                count *= gb(r-prev,j-prev,q)
                prev = j
        f.append(count)
    return f

def flag_gamma(r,q,m):
    N = gb(r,1,q)
    removed = (q-m)**(r-1)
    b = [v - (v//N)*removed if u & 1 else v
         for u,v in enumerate(ambient_flags(r,q))]
    for j in range(r-1):
        bit = 1 << j
        for u in range(len(b)):
            if u & bit:
                b[u] -= b[u^bit]
    a = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            a[s.bit_count()] += b[(len(b)-1)^s]
    return a

y = sp.Symbol("y")
cases = 0
for r in range(4,13):
    for q in (2,3,5,7,8):
        full, lower = ambient_gamma(r,q), ambient_gamma(r-1,q)
        for m in range(1,q+1):
            a = flag_gamma(r,q,m)
            assert a == [v - (q-m)**(r-1)*(lower[k] if k<len(lower) else 0)
                         for k,v in enumerate(full)]
            g = sp.Poly.from_list(a[::-1], y)
            assert g.count_roots(-sp.oo,0) == g.degree() and a[0] > 0
            cases += 1
print("Exact flag/deletion-identity and negative-root checks:", cases,
      "cases, ranks 4..12; inv=des path coefficients checked through rank 14.")

# Exact discrete minimizers in rank 5, using monotonicity on each side of t=h/b.
for q in (7,31,127,509,2039,8191):
    b = q**2*(q+1)*(2*q*q+q+1)
    h = q**4*(q*q+1)*(q**3+2*q*q+2*q+2)
    C = q*q*(q+1)**2*(q*q+1)**2
    def t(m):
        return q**4-(q-m)**4
    def R(m):
        return Fraction((b*t(m)+h)**2,4*q**6*t(m)*C)
    lo, hi = 1, q
    while lo < hi:
        mid = (lo+hi)//2
        if b*t(mid) < h:
            lo = mid+1
        else:
            hi = mid
    m = min({max(1,lo-1),lo},key=R)
    print("q, minimizing m, floor(10^6 R), floor(10^3 q(R-2)):",
          q,m,int(10**6*R(m)),int(10**3*q*(R(m)-2)))
```
