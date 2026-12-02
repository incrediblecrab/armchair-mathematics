```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

N = [{1,2,3}, {3,4,5}, {5,6,7}, {7,8,9}, {9,1}]
b = tuple(map(len, N))
J = range(5)
zero = (0,)*5
hall = [(len(set().union(*(N[j] for j in J if m >> j & 1))),
         tuple(j for j in J if not (m >> j & 1))) for m in range(32)]

# Matching rank is unchanged by clipping each count to its slot capacity.
rank = {k: min(c + sum(k[j] for j in outside) for c, outside in hall)
        for k in product(*(range(d+1) for d in b))}
V = sorted((k for k in rank if all(
    k[j] == b[j] or rank[k[:j]+(k[j]+1,)+k[j+1:]] > rank[k]
    for j in J)), key=lambda k: (rank[k], k))
index = {v:i for i,v in enumerate(V)}
r = [rank[v] for v in V]
assert V[0] == zero and V[-1] == b and r[-1] == 9
pred = [[index[u] for u in product(*(range(a+1) for a in v))
         if u != v and u in index] for v in V]
print("Flat orbits by rank:", [r.count(i) for i in range(10)])

def gamma(n):
    # A coded count b[j] denotes the entire block, of actual size n[j].
    C = []
    for j in J:
        counts = list(range(b[j])) + [n[j]]
        C.append([[comb(v,u) for u in counts[:i+1]] for i,v in enumerate(counts)])

    F = [[1]]
    for i in range(1,len(V)):
        v, rv = V[i], r[i]
        rows = [C[j][v[j]] for j in J]
        A = [[0]*(a+1) for a in range(rv)]
        for p in pred[i]:
            u = V[p]
            w = (rows[0][u[0]] * rows[1][u[1]] * rows[2][u[2]]
                 * rows[3][u[3]] * rows[4][u[4]])
            row = A[r[p]]
            for k,c in enumerate(F[p]):
                row[k] += w*c

        # Prop. 4.6: A[a] sums F over all rank-a subflats of this fixed flat.
        f = [0]*(rv+1)
        for a,row in enumerate(A):
            d = rv-a
            for k,c in enumerate(row):
                z = -((-1)**d)*c
                for s in range(d+1):
                    f[k+s] += z
        F.append(f)

    # Both identities of Prop. 4.7, using the top flat's rank sums.
    h, xh = f[:], f[:]
    for a,row in enumerate(A):
        d = 9-a
        for k,c in enumerate(row):
            h[d+k] += (-1)**d*c
            xh[k] += (-1)**d*c
    assert h[9] == 0 and xh == [0]+h[:9]
    rem = h[:9]
    g = []
    for i in range(5):
        g.append(rem[i])
        for j in range(8-2*i+1):
            rem[i+j] -= g[i]*comb(8-2*i,j)
    assert not any(rem)
    return tuple(g)

t = sp.symbols("t")
def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    P = sp.Poly(list(reversed(g)), t, domain=sp.QQ)
    D = P.exquo(P.gcd(P.diff()))
    S = D.sturm()
    left = variations([(-1)**p.degree()*sp.sign(p.LC()) for p in S])
    right = variations([sp.sign(p.TC()) for p in S])
    return D.degree(), left, right

G = {}
for L in (8,32,128):
    hist = Counter()
    ratios = []
    for mask in range(32):
        n = tuple(L if mask >> j & 1 else b[j] for j in J)
        g = G[L,mask] = gamma(n)
        assert min(g) > 0
        degree, left, right = sturm(g)
        hist[degree,left,right] += 1
        ratio = Fraction(4*g[2]**2, 9*g[1]*g[3])
        ratios.append((ratio,mask))
        if left-right < degree:
            print("COUNTEREXAMPLE:", n, "ascending G:", g,
                  "square-free degree, V(-inf), V(0):", (degree,left,right))
    print("L =", L, "Sturm histogram (deg D,V(-inf),V(0)):", dict(hist))
    print("Newton violations:", sum(q < 1 for q,m in ratios),
          "minimum 4g2²/(9g1g3) and mask:", min(ratios))
    for mask in (0,3,5,31):
        print("  enlarged blocks", tuple(j+1 for j in J if mask >> j & 1),
              "ascending G:", G[L,mask])

# Seek one exact, independently readable sign certificate for all 96 quartics.
polys = set(G.values())
print("Distinct quartics:", len(polys))
for resolution in (1,4,16):
    grid = sorted({-Fraction(m,resolution)*Fraction(2)**e
                   for e in range(-20,21) for m in range(resolution,2*resolution)})
    cuts = []
    for z in grid:
        p,q = z.numerator,z.denominator
        weights = [p**i*q**(4-i) for i in range(5)]
        sign = (-1,1,-1)[len(cuts)]
        margin = min(sign*sum(c*w for c,w in zip(g,weights)) for g in polys)
        if margin > 0:
            cuts.append((z,sign,margin))
            if len(cuts) == 3:
                break
    if len(cuts) == 3:
        print("Common cuts (p/q, sign, minimum sign*q^4*G(p/q)):", cuts)
        break
```
