```python
from itertools import product
from math import comb, prod
from collections import Counter
import sympy as sp

# A,B,C,D are bits 0,1,2,3. Profile entry 4 denotes a full block.
c = [0 if I == 0 else 4 if I.bit_count() == 1 else
     6 if I.bit_count() == 2 and I != 12 else 8 for I in range(16)]
assert all(c[I] + c[J] >= c[I | J] + c[I & J]
           for I in range(16) for J in range(16))
assert all(c[I] <= c[I | J] for I in range(16) for J in range(16))
profiles = list(product(range(5), repeat=4))
# Counts can be capped at 4: adjoining i to I costs at most c({i})=4.
rank = {p: min(c[I] + sum(p[j] for j in range(4) if not I & (1 << j))
               for I in range(16)) for p in profiles}
flats = sorted((p for p in profiles if all(
    p[j] == 4 or rank[p[:j] + (p[j]+1,) + p[j+1:]] > rank[p]
    for j in range(4))), key=rank.get, reverse=True)
assert flats[0] == (4,)*4 and rank[flats[0]] == 8
print("flat profile counts by rank:", sorted(Counter(map(rank.get, flats)).items()))
proper = flats[1:]  # includes the bottom, excludes the top
edges = []
for i, p in enumerate(proper):
    e = []
    for j, q in enumerate(proper[:i]):
        if rank[q] > rank[p] and all(x <= y for x,y in zip(p,q)):
            e.append((j, rank[q]-rank[p], tuple(zip(p,q))))
    edges.append(e)
stable = [m for m in range(64) if not m & (m << 1)]

def gamma(a,b):
    ns = (a,a,b,b)
    ways = [{(x,y): 1 if y == 4 else comb(n-x,y-x)
             for x in range(5) for y in range(x,5)} for n in ns]
    flags = []
    for i,p in enumerate(proper):
        # Entry k counts flags strictly above a fixed p; bit h records rank r+h+1.
        row = [0] * (1 << (7-rank[p]))
        row[0] = 1
        for j,d,pairs in edges[i]:
            w = prod(wt[key] for wt,key in zip(ways,pairs))
            for k,f in enumerate(flags[j]):
                row[((2*k+1) << (d-1))] += w*f
        flags.append(row)
    h = flags[-1][:]
    for bit in (1,2,4,8,16,32,64):
        for m in range(128):
            if m & bit:
                h[m] -= h[m ^ bit]
    # Theorem 4.9: complement is in [7], but the stable set is in [6].
    return tuple(sum(h[127 ^ m] for m in stable if m.bit_count() == k)
                 for k in range(4))

grid = {(a,b): gamma(a,b) for a,b in product(range(4,11), repeat=2)}
u,v = sp.symbols("u v")  # u=a-4, v=b-4
Vinv = sp.Matrix([[i**j for j in range(7)] for i in range(7)]).inv()
G = []
for k in range(4):
    T = Vinv * sp.Matrix(7,7,lambda i,j: grid[4+i,4+j][k]) * Vinv.T
    G.append(sp.Poly.from_dict({(i,j): T[i,j] for i,j in product(range(7),repeat=2)
                                if T[i,j]}, (u,v), domain=sp.QQ))

def at(P,a,b):
    return sum(h*(a-4)**i*(b-4)**j for (i,j),h in P.terms())

for a,b in [(11,4),(4,16),(13,19)]:
    assert tuple(at(P,a,b) for P in G) == gamma(a,b)

def disc(z):
    D,C,B,A = z  # ascending gamma coefficients
    return B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D

Delta = disc(G)
for a,b in [(4,4),(4,10),(10,4),(10,10),(13,19)]:
    g = tuple(at(P,a,b) for P in G)
    print("sample a,b,gamma,discriminant:", a,b,g,disc(g))
print("shifted gamma polynomials (degrees, #negative coefficients, constant):",
      [(P.degree_list(), sum(1 for h in P.coeffs() if h < 0), P.TC()) for P in G])

def stats(P):
    h = P.coeffs()
    return (P.degree_list(), P.total_degree(), len(h),
            sum(1 for t in h if t < 0), min(h), P.TC())

print("shifted discriminant (bidegree,total degree,#nonzero,#negative,min nonzero,constant):",
      stats(Delta))
if any(t < 0 for t in Delta.coeffs()):
    def cone(P, swap):
        # Substitute (u,v)=(s+t,s) or (s,s+t).
        out = {}
        for (i,j),h in P.terms():
            n = j if swap else i
            for k in range(n+1):
                key = (i+j-k,k)
                out[key] = out.get(key,0) + h*comb(n,k)
        return sp.Poly.from_dict(out,(u,v),domain=sp.QQ)
    halves = [cone(Delta,swap) for swap in (False,True)]
    print("discriminant on the two parameter cones:", [stats(P) for P in halves])
    if any(any(t < 0 for t in P.coeffs()) for P in halves):
        for a in [4,5,6,7,8,9,10,12,16,24,32,64,128,256,1024]:
            p = Delta.eval(u,a-4)
            ints = p.intervals(inf=0,eps=sp.Rational(1,8))
            print("a, isolating intervals for discriminant roots in b-4>=0:",a,ints)
            probes = {4}
            for ((l,r),mult) in ints:
                probes.update(4+int(t)+d for t in (l,r) for d in (-1,0,1,2))
            for b in sorted(probes):
                if b >= 4 and p.eval(b-4) < 0:
                    g = gamma(a,b)
                    assert g == tuple(at(P,a,b) for P in G)
                    print("COUNTEREXAMPLE:", a,b,g,disc(g))
                    break
            else:
                continue
            break
```
