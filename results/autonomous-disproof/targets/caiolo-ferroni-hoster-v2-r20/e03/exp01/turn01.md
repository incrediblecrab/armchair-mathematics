```python
from math import comb
from collections import Counter, defaultdict
import sympy as sp
from sympy.polys.rings import ring

# Component types: (vector dimension, contains the deleted point).
C = [(k, 0) for k in range(5)] + [(k, 1) for k in range(2, 6)]
def rank(T):
    (a, e), (b, f) = T
    return a + b - e*f

types = sorted(((A, B) for A in C for B in C
                if A[1] == B[1] or A[0] == 0 or B[0] == 0), key=rank)
r = list(map(rank, types))
assert len(types) == 49 and r[-1] == 9

def component_counts(q):
    g = {(0, 0): 1}
    for n in range(1, 6):
        for k in range(n+1):
            g[n, k] = g.get((n-1, k-1), 0) + q**k*g.get((n-1, k), 0)
    N = {}
    for k, e in C:
        for n, f in C:
            through = g.get((n-1, k-1), 0) if f else 0
            N[(k, e), (n, f)] = through if e else g.get((n, k), 0)-through
    return N

def compute(q, s, direct=False):
    L, R = component_counts(q), component_counts(s)
    N = [[L[A, D]*R[B, E] for D, E in types] for A, B in types]
    F = [[1]]
    for j in range(1, len(types)):
        f = [0]*(r[j]+1)
        for i in range(j):
            if not N[i][j]:
                continue
            d = r[j]-r[i]
            assert d > 0
            w = -((-1)**d)*N[i][j]
            for k, c in enumerate(F[i]):
                v = w*c
                for b in range(d+1):
                    f[k+b] += v
        F.append(f)
    # F is the bottom row of B^{-1}; multiply on the right by Z(-x).
    j = len(types)-1
    h = F[j].copy()
    for i in range(j):
        d = r[j]-r[i]
        w = (-1)**d*N[i][j]
        for k, c in enumerate(F[i]):
            h[d+k] += w*c
    assert h.pop() == 0 and h == h[::-1]

    if direct:
        # Aggregated incidence matrix entries sum over all lower flats
        # of type i inside one fixed upper flat of type j.
        m = len(types)
        mu = [[0]*m for _ in range(m)]
        H = [[1]]
        for j in range(m):
            mu[j][j] = 1
            for i in range(j):
                mu[i][j] = -sum(mu[i][k]*N[k][j] for k in range(i, j))
            if j == 0:
                continue
            hj = [0]*r[j]
            for i in range(j):
                if not N[i][j]:
                    continue
                d = r[j]-r[i]
                # Coefficients of chi^rev before the sign twist.
                a = [0]*(d+1)
                for k in range(i, j+1):
                    a[r[k]-r[i]] += mu[i][k]*N[k][j]
                assert sum(a) == 0
                partial = 0
                for b in range(d):
                    partial += a[b]
                    Kb = (-1)**(d+1)*partial
                    for k, c in enumerate(H[i]):
                        hj[k+b] += c*Kb
            H.append(hj)
        assert H[-1] == h

    gamma = []
    for k in range(5):
        gamma.append(h[k]-sum(comb(8-2*i, k-i)*g for i, g in enumerate(gamma)))
    return gamma

z = sp.Symbol("z")
def polynomial(g):
    return sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)

def variations(signs):
    signs = [a for a in signs if a]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    p = polynomial(g)
    seq = p.sturm()
    return tuple(variations(signs) for signs in (
        [sp.sign(f.LC())*(-1)**f.degree() for f in seq],
        [sp.sign(f.nth(0)) for f in seq],
        [sp.sign(f.LC()) for f in seq]))

stats = Counter()
samples = {}
for i in range(1, 17):
    for j in range(i, 17):
        q, s = 2**i, 2**j
        g = compute(q, s, direct=(i == j == 1))
        v = sturm(g)
        stats[v] += 1
        samples[q, s] = g
        if v != (4, 0, 0):
            assert compute(q, s, direct=True) == g
            print("Exceptional parameter, directly rechecked:", q, s, g, v,
                  polynomial(g).intervals(), flush=True)
print("Sturm variations (-infinity,0,+infinity):", dict(stats))
for pair in [(2, 2), (2, 4)]:
    print(pair, "ascending gamma:", samples[pair])
print("Discriminant at (2,2):", polynomial(samples[2, 2]).discriminant(), flush=True)

A, Q, S = ring("q,s", sp.ZZ)
G = compute(Q, S)
def evaluate(P, q, s):
    return sum(int(c)*q**i*s**j for (i, j), c in P.items())

assert all([evaluate(P, *pair) for P in G] == g for pair, g in samples.items())
print("Gamma coefficient bidegrees and support sizes:",
      [(max(i for i,j in p), max(j for i,j in p), len(p)) for p in G], flush=True)

e, d, c, b, a = G
I = c*c - 3*b*d + 12*a*e
J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
raw = 4*I**3-J**2
assert all(int(t) % 27 == 0 for t in raw.values())
disc = A.from_dict({m: int(t)//27 for m,t in raw.items()})
assert evaluate(disc, 2, 2) == polynomial(samples[2, 2]).discriminant()

def shifted_certificate(P):
    # First s=q+v, then q=2+u, in the ordinary monomial basis.
    intermediate = defaultdict(int)
    for (i,j), t in P.items():
        for h in range(j+1):
            intermediate[i+j-h, h] += int(t)*comb(j, h)
    final = defaultdict(int)
    for (n,h), t in intermediate.items():
        for k in range(n+1):
            final[k,h] += t*comb(n,k)*2**(n-k)
    nz = {m:t for m,t in final.items() if t}
    neg = [(m,t) for m,t in nz.items() if t < 0]
    return dict(positive=sum(t > 0 for t in nz.values()), negative=len(neg),
                constant=final[0,0], min_nonzero=min(nz.values()),
                degrees=(max(i for i,j in nz), max(j for i,j in nz)),
                first_negative=neg[:1])

for label, P in [("gamma constant", e), ("gamma leading", a), ("discriminant", disc)]:
    print(label, shifted_certificate(P), flush=True)
```
