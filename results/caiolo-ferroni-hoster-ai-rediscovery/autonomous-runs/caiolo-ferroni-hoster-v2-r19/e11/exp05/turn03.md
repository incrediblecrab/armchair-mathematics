```python
from itertools import combinations
import sympy as sp

q, t = sp.symbols("q t")
n, L, I, M = sp.symbols("n L I M")
s = (q+1)*(q**2+1)
h = q**2+q+1
p = (q**2+1)*h

# L is the number of secants, I their point incidences, and M the
# number of missing planes, each with a single full line as trace.
f = {(): 1, (1,): n, (2,): L, (1,2): I,
     (3,): q**2*p-M, (1,3): n*p-q*M,
     (2,3): L*h-M, (1,2,3): I*h-q*M}
for T, v in list(f.items()):
    f[T+(4,)] = v*(q*s, s, h, q+1)[T[-1] if T else 0]

def beta(T):
    return sum((-1)**(len(T)-k)*f[U]
               for k in range(len(T)+1) for U in combinations(T,k))

gam = (beta((1,2,3,4)), sum(beta(T) for T in ((2,3,4),(1,3,4),(1,2,4))),
       beta((2,4)))
K = I-L
e = q**2+1
compact = (q**3*(K-h*(n-e))-q*s+1,
           q**3*(L+h*(n-2*e))+(h-1)*K-n*(s-1)-q*(q-1)*M+3*(q*s-1),
           (h-1)*L-q*s+1)
assert all(sp.expand(a-b) == 0 for a,b in zip(gam, compact))

N = q**3*(q+1)/2
empty = q**2*(q**2-1)/2
single = q**4*(q+1)/2
sub = {n:N, L:q**3*s-empty-single, I:N*s-single, M:q**2*(q+1)}
A,B,C = (sp.expand(g.subs(sub)) for g in compact)

# This linear certificate implies B > 2A/q + qC >= sqrt(8AC).
D = sp.factor(2*(q*B-2*A-q**2*C))
print("2(qB-2A-q^2 C) =", D)
for base in (1,2,3,5):
    coeffs = sp.Poly(D.subs(q,t+base),t).all_coeffs()[::-1]
    if all(v >= 0 for v in coeffs) and coeffs[0] > 0:
        print("positive certificate in t=q-%s, ascending:" % base, coeffs)
        break
else:
    raise AssertionError("no shift certificate")
for prime, expected in ((5,(3559346,4537462,518971)), (7,(115732947,90790893,7076721))):
    assert tuple(g.subs(q,prime) for g in (A,B,C)) == expected
print("J =", sp.series(sp.cancel(4*A*C/B**2), q, sp.oo, 3))

# Check the one-variable classification used for lines and tangent
# planes, including the exceptional singleton count at q=3.
for v in (3,5,7,11,13,17,19,23,29,31):
    sq = {j*j%v for j in range(1,v)}
    S = set(range(v)) - {(-j)%v for j in sq}
    dirs = [(1,b,c) for b in range(v) for c in range(v)]
    dirs += [(0,1,c) for c in range(v)] + [(0,0,1)]
    norms = [(a*c+b*b)%v for a,b,c in dirs]
    assert norms.count(0) == v+1 and sum(g in sq for g in norms) == v*(v+1)//2
    hist = {}
    for g in set(norms):
        counts = [0]*(v+1)
        for ell in range(v):
            for d in range(v):
                counts[sum((d+ell*y-g*y*y)%v in S for y in range(v))] += 1
        hist[g] = counts
    miss = [v**2*sum(hist[g][k] for g in norms) for k in (0,1)]
    assert miss == [v**2*(v**2-1)//2, v**4*(v+1)//2 + (81 if v==3 else 0)]
    print("q =",v,"empty/singleton affine lines =",miss)
```
