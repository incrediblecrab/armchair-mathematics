```python
import itertools as it
from collections import Counter
import sympy as sp

# Explain the observed n*(1-R) near 2, and test whether a still more
# concentrated triangle could cross the threshold beyond the numerical scan.
# T is any triangle, not necessarily in the core. For every type i let c_i
# be its 0/1 adjacency row into T and d_i its row sum (at most two).
# Y_ij = c_i.c_j - d_i*d_j/3 is PSD: it is the Gram matrix of centered
# rows. Thus 4n^2-9s+ >= sum_ij w_i*w_j F_ij with the F below.
rows = [x for x in it.product(range(2),repeat=3) if sum(x)<=2]
def F(x,y,a):
    return 4-(3*a+3*sum(b*c for b,c in zip(x,y))-sum(x)*sum(y))**2

worst = {}
for d,e in it.combinations_with_replacement(range(3),2):
    worst[d,e] = min(F(x,y,a) for x in rows if sum(x)==d
                     for y in rows if sum(y)==e for a in (0,1)
                     if not (a and sum(b*c for b,c in zip(x,y))>=2))
print("minimum ordered-pair gap coefficients by triangle degrees:",worst)
for i in range(3):
    x = tuple(int(j!=i) for j in range(3))
    assert all(F(x,y,y[i]) == 4-sum(y)**2 for y in rows)
assert worst[2,2]==0 and worst[1,2]==-12 and min(worst.values())==-21

# Let M be the mass on the three seed types, G the other mass of
# triangle-degree two, B the mass of triangle-degree zero or one.
# This is an all-weight certificate, not a spectral monotonicity claim.
M,G,B = sp.symbols("M G B", nonnegative=True)
bound = 6*M*B-24*G*B-21*B**2
assert sp.expand(bound.subs(M,4*(G+B))-3*B**2)==0
print("universal concentrated-triangle lower bound on 4n^2-9s+:",
      sp.factor(bound),"; for M >= 4(G+B) it is at least 3*B^2")

# Enumerate ALL ways a triangle intersects the core and attaches to it.
# Beyond its own three vertices, no further added types are needed for
# this exact calculation. All possibilities can also be extended by
# adding duplicates of a triangle vertex without increasing the deficiency.
core = [[int((i-j)%7 not in (0,1,6)) for j in range(7)] for i in range(7)]
coretri = [sum(1<<i for i in q) for q in it.combinations(range(7),3)
           if all(core[i][j] for i,j in it.combinations(q,2))]
masks = [a for a in range(128) if all(a&q!=q for q in coretri)]
ind = [not any(core[i][j] and m>>i&1 and m>>j&1
               for i,j in it.combinations(range(7),2)) for m in range(128)]
nb = [sum(a<<i for i,a in enumerate(r)) for r in core]
for k in range(4):
    hist = Counter()
    for q in it.combinations(range(7),3-k):
        if not all(core[i][j] for i,j in it.combinations(q,2)): continue
        mandatory = sum(1<<i for i in q)
        cand = [a for a in masks if a&mandatory==mandatory]
        for extra in it.product(cand,repeat=k):
            if any(not ind[a&b] for a,b in it.combinations(extra,2)): continue
            if k==3 and extra[0]&extra[1]&extra[2]: continue
            columns = [nb[i] for i in q]+list(extra)
            ds = [sum(c>>j&1 for c in columns) for j in range(7)]
            assert max(ds)<=2
            hist[sum(4-d*d for d in ds)]+=1
    print("new vertices in seed, legal labeled configurations, minimum core deficiency,"
          " count at minimum:",k,sum(hist.values()),min(hist),hist[min(hist)])

# Match the asymptotic upper and lower bounds exactly. Seed bag sizes
# are u,u,u. The other bag sizes are fixed, W=sum w_j, H=sum w_j*d_j^2.
# All O(1) terms below are fixed rational constants for a fixed choice.
u,s,W,H,C,K = sp.symbols("u s W H C K",positive=True)
# Negative Gram upper bound: seed-seed residual 2/3 and seed-light d_j/3.
upper = 4*u**2+sp.Rational(2,3)*u*H+C
# Rayleigh lower bound on lambda_1 with test vector 2 on each seed
# vertex and d_j on each other vertex. K is the light-light numerator.
lower = ((24*u**2+4*u*H+K)/(12*u+H))**2
for name,f in (("lower",lower),("upper",upper)):
    n=3*u+W
    limit=sp.factor(sp.limit(n*(1-9*f/(4*n**2)),u,sp.oo))
    assert sp.simplify(limit-(4*W-H)/2)==0
    print(name,"exact limit of n*(1-R):",limit)
```
