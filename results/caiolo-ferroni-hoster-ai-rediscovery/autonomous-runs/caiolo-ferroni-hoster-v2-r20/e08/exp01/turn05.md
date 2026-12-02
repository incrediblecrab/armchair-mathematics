```python
from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction

# Starting at the binary minimizer's q-analogue, add n generic points
# *inside* a fixed rank-h flat instead of deleting points there.
# For old span U and new subset S, rank(U,S)=dim U+min(|S|,h-dim(U intersect P)).
# This is representable over a purely transcendental extension of F_q.
@cache
def g(q,n,k):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return g(q,n-1,k-1)+q**k*g(q,n-1,k)

subs = [s for z in range(5) for s in combinations(range(1,5),z)]
wanted = [(),(1,),(2,),(3,),(1,3)]
def flag_row(q,h,n):
    # Rational subspace U, dim U=k, dim(U intersect P)=d. If d<h,
    # include exactly t<h-d marked points; if d=h, include all of them.
    ranks = [[] for _ in range(6)]
    for k in range(6):
        for d in range(max(0,k+h-5),min(k,h)+1):
            for t in ([-1] if d==h else range(min(n,h-d-1)+1)):
                ranks[k+max(0,t)].append((k,d,t))
    @cache
    def down(a,b):
        i,e,s = a
        k,d,t = b
        if not (e<=d and i-e<=k-d): return 0
        if s<0 and t>=0: return 0
        avail = n if t<0 else t
        if s>avail: return 0
        return (g(q,d,e)*g(q,k-d,i-e)*q**((d-e)*(i-e))
                *(1 if s<0 else comb(avail,s)))
    @cache
    def chains(S,b):
        if not S: return 1
        return sum(down(a,b)*chains(S[:-1],a) for a in ranks[S[-1]])
    top, = ranks[5]
    flag = {s:chains(s,top) for s in subs}
    row = tuple(sum((-1)**len(s)*v for s,v in flag.items() if all(i in s for i in u))
                for u in wanted)
    down.cache_clear()
    chains.cache_clear()
    return row

def margins(row):
    A,U,V,T,J = row
    B,C = U+V+T-3*A,J-U-T+A
    return U*T-A*J,B*B-4*A*C
assert flag_row(2,3,0)==(1024,1984,2480,2480,4340)
def diffs(xs):
    ans = []
    while xs:
        ans.append(xs[0])
        xs = [b-a for a,b in zip(xs,xs[1:])]
    return ans

for h in (2,3,4,5):
    # A chain chooses at most h-1 marked points before saturation.
    # Its rational subspace chain has degree at most binom(5,2)=10 in q.
    # Thus 21 x (2h-1) evaluations determine either quadratic margin.
    ni = 2*h-1
    tab = [[margins(flag_row(q,h,n)) for n in range(ni)] for q in range(2,23)]
    coeffs = []
    for z in (0,1):
        first = [diffs([x[z] for x in line]) for line in tab]
        poly = [diffs([line[j] for line in first]) for j in range(ni)]
        coeffs.append(poly)
        neg = [(i,j,c) for j,col in enumerate(poly) for i,c in enumerate(col) if c<0]
        print("h, margin, nonzero binomial coefficients, negative coefficients, constant:",
              h,("gap","disc")[z],sum(bool(c) for col in poly for c in col),neg[:12],poly[0][0])
    for q,n in [(23,21),(29,1000),(31,31**3)]:
        check = [sum(comb(n,j)*comb(q-2,i)*c for j,col in enumerate(poly)
                     for i,c in enumerate(col) if j<=n and i<=q-2) for poly in coeffs]
        assert tuple(check)==margins(flag_row(q,h,n))
    # Scale the new population against the old; show the closest sampled quotient.
    for q in [2,3,11,101]:
        rr = []
        for n in sorted({0,1,2,3,5,10,*[k*q**j for j in range(1,6) for k in (1,2,4)]}):
            A,U,V,T,J = flag_row(q,h,n)
            rr.append((Fraction(U*T,A*J),n))
        print("q, smallest sampled ratio and population:",q,*min(rr))
```
