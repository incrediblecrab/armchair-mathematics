```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from math import comb, factorial
import sympy as sp

u,v = sp.symbols("u v", nonnegative=True)
r = 5
cuts = {}
for S in (0,1,2,4,5):
    T = S
    while True:
        cuts.setdefault(T,[0,0,0])[S.bit_count()] += (-1)**(S.bit_count()-T.bit_count())
        if not T:
            break
        T = (T-1)&S

@cache
def hyper(c):
    # Per hyperplane, omit only factors common to the three gamma coefficients.
    by_den = {}
    for p in range(c,5):
        rates = [1]*5
        rates[p-1],rates[4] = 1+u,1+v
        for T,row in cuts.items():
            ds = []
            z = 0
            for i,a in enumerate(rates):
                if i and T>>(i-1)&1:
                    z = 0
                z += a
                ds.append(z)
            den = sp.prod(ds)
            dest = by_den.setdefault(den,[0]*3)
            for j,h in enumerate(row):
                dest[j] += comb(p-1,c-1)*h
    g = [sp.factor(sp.cancel(sum(Qj[j]/den for den,Qj in by_den.items())))
         for j in range(3)]
    L = sp.factor(sp.lcm([sp.denom(h) for h in g]))
    if L.subs({u:0,v:0})<0:
        L = -L
    P = [sp.Poly(sp.cancel(h*L),u,v) for h in g]
    return g,L,P

def upper_hull(rows):
    # Normalize by B, then maximize xy = AC/B^2 on the convex hull.
    pts = sorted({(Q(a,b),Q(c,b)) for a,b,c in rows if b})
    def cross(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    H = []
    for z in pts:
        while len(H)>=2 and cross(H[-2],H[-1],z)>=0:
            H.pop()
        H.append(z)
    opts = [(a*b,a,b) for a,b in H]
    for (a,b),(c,d) in zip(H,H[1:]):
        if c==a or d==b:
            continue
        t = -(a*(d-b)+b*(c-a))/(2*(c-a)*(d-b))
        if 0<t<1:
            x,y = a+t*(c-a),b+t*(d-b)
            opts.append((x*y,x,y))
    z,x,y = max(opts)
    lam,mu = 1/(2*x),1/(2*y)
    assert all(b>=lam*a+mu*c for a,b,c in rows)
    return 1/(4*z),lam,mu

allrows = []
for c in (2,3,4):
    g,L,P = hyper(c)
    mons = sorted(set.union(*(set(h.monoms()) for h in P)))
    rows = [tuple(int(h.coeff_monomial(m)) for h in P) for m in mons]
    assert all(min(row)>=0 and row[1]>0 for row in rows)
    allrows.extend(rows)
    print("cap",c,"positive denominator",L,"rows",len(rows),
          "individual ratio lower bound, lambda, mu",upper_hull(rows))
    print("rank-five separator: -16 times normalized contribution at -1/4 =",
          sp.factor(-16*g[0]+4*g[1]-g[2]),flush=True)
ratio,lam,mu = upper_hull(allrows)
print("all hyperplane types: B>=lambda*A+mu*C, ratio lower bound, lambda, mu",
      ratio,lam,mu,flush=True)

# Compare the finite threshold cone, which does not use a polynomial denominator.
K = []
for c in range(2,5):
    groups = [[[0]*3 for ell in range(6)] for k in range(6)]
    for pi in permutations(range(1,6)):
        asc = [pi[i]<pi[i+1] for i in range(4)]
        if asc[-1] or any(a and b for a,b in zip(asc,asc[1:])):
            continue
        for k in range(1,6):
            w = sum(comb(p-1,c-1) for p in range(c,5) if pi[p-1]<=k)
            for ell in range(pi[-1],6):
                groups[k][ell][sum(asc)] += w
    K.extend(tuple(row) for line in groups for row in line if any(row))
print("threshold cone bound, lambda, mu",upper_hull(K),flush=True)

# Rebuild the complementary disjoint-cap subfamily U_{2,s} + U_{3,t}
# by the independent D H*=U recurrence. Every flag has at most one
# partial 2-block flat and at most two partial 3-block flats, so each
# flag count, and hence gamma, has bidegree at most (1,2) in (s,t).
def product_gamma(s,t):
    ranks = {(a,b):min(a,2)+min(b,3)
             for a in (0,1,s) for b in (0,1,2,t)}
    del ranks[s,t]
    solved = {}
    for (a,b),i in sorted(ranks.items(),key=lambda z:-z[1]):
        d = 5-i
        h = [(-1)**(d-1)]*d
        for (A,B),p in solved.items():
            if A<a or B<b:
                continue
            e = ranks[A,B]-i
            w = (-1)**e*comb(s-a,A-a)*comb(t-b,B-b)
            for j,vv in enumerate(p):
                for k in range(e+1):
                    h[j+k] -= w*vv
        solved[a,b] = h
    a,b,c,b1,a1 = solved[0,0]
    assert (a,b)==(a1,b1)
    return a,b-4*a,c-2*b+2*a

s,t = sp.symbols("s t")
g = []
for j in range(3):
    polys = [sp.interpolate([(T,product_gamma(S,T)[j]) for T in (4,5,6)],t)
             for S in (3,4)]
    g.append(sp.factor(polys[0]+(s-3)*(polys[1]-polys[0])))
print("U2,s + U3,t gamma",g)
assert tuple(p.subs({s:7,t:19}) for p in g)==(918,8513,3584)
a,b,c = [sp.Poly(p,s,t).coeff_monomial(s*t**2) for p in g]
print("s,t both tending to infinity: limiting B²/(4AC)",b*b/(4*a*c))
```
