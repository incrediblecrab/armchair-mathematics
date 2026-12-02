```python
from itertools import product
from collections import Counter
import sympy as sp

edges = [(5, i) for i in range(5)] + [(i, (i+1) % 5) for i in range(5)]

def bicircular_rank(state):
    parent = list(range(6))
    vertices = [1]*6
    edge_count = [0]*6
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for (i, j), n in zip(edges, state):
        if not n:
            continue
        a, b = root(i), root(j)
        if a != b:
            parent[b] = a
            vertices[a] += vertices[b]
            edge_count[a] += edge_count[b]
        edge_count[a] += n
    return sum(min(vertices[i], edge_count[i]) for i in range(6) if parent[i] == i)

states = list(product(range(3), repeat=10))
rank = [bicircular_rank(t) for t in states]
steps = [3**(9-k) for k in range(10)]
flats = {t: r for i, (t, r) in enumerate(zip(states, rank))
         if all(v == 2 or rank[i+s] > r for v, s in zip(t, steps))}

def orbit(t):
    a, b = t[:5], t[5:]
    return min(a[k:]+a[:k]+b[k:]+b[:k] for k in range(5))

rep = {t: orbit(t) for t in flats}
reps = sorted(set(rep.values()), key=lambda t: (flats[t], t))
idx = {t: i for i, t in enumerate(reps)}
r = [flats[t] for t in reps]
def masks(t):
    return (sum(1 << k for k, v in enumerate(t) if v),
            sum(1 << k for k, v in enumerate(t) if v == 2))

upper = [(*masks(t), idx[rep[t]]) for t in flats]
rows = []
for i, t in enumerate(reps):
    s, f = masks(t)
    row = Counter()
    for S, F, j in upper:
        if r[j] <= r[i] or s & ~S or f & ~F:
            continue
        new_single = (S ^ F) & ~s
        a, b = (new_single & 31).bit_count(), (new_single >> 5).bit_count()
        row[j, a, b] += 1
    rows.append(list(row.items()))

assert r[0] == 0 and r[-1] == 6 and r.count(6) == 1
print("flat types by rank:", [list(flats.values()).count(k) for k in range(7)])
print("rotation orbits by rank:", [r.count(k) for k in range(7)])

def compute(p, q, check_flags=False):
    powers = [[p**a * q**b for b in range(6)] for a in range(6)]
    h = [None]*len(reps)
    flags = [None]*len(reps) if check_flags else None
    for i in reversed(range(len(reps))):
        n = 6-r[i]
        # Column solve B H = D, with B_ij=(-1)^d(1+...+x^d), D_ij=(-x)^d.
        v = [0]*n + [(-1)**n]
        bins = [[0]*(n+1) for _ in range(n+1)]
        if check_flags:
            counts = {0: 1}
        for (j, a, b), multiplicity in rows[i]:
            w = multiplicity*powers[a][b]
            d = r[j]-r[i]
            for k, c in enumerate(h[j]):
                bins[d][k] += w*c
            if check_flags and r[j] < 6:
                bit = 1 << (r[j]-1)
                for mask, c in flags[j].items():
                    m = bit | mask
                    counts[m] = counts.get(m, 0) + w*c
        for d in range(1, n+1):
            sign = (-1)**(d+1)
            for k in range(n-d+1):
                c = sign*bins[d][k]
                for ell in range(k, k+d+1):
                    v[ell] += c
        if n:
            assert v.pop() == 0
            assert v == v[::-1]
        h[i] = v
        if check_flags:
            flags[i] = counts
    v = h[0]
    A = v[0]
    B = v[1]-5*A
    C = v[2]-10*A-3*B
    if check_flags:
        beta = [flags[0].get(m, 0) for m in range(32)]
        for k in range(5):
            for m in range(32):
                if m & (1 << k):
                    beta[m] -= beta[m ^ (1 << k)]
        g = [0]*3
        for m in range(16):
            if not (m & (m << 1)):
                g[m.bit_count()] += beta[31 ^ m]
        assert g == [A, B, C]
    return A, B, C

grid = {(p,q): compute(p,q,(p,q)==(2,2)) for p in range(2,8) for q in range(2,8)}
s, t = sp.symbols("s t")  # s=p-2, t=q-2
Vinv = sp.Matrix([[i**k for k in range(6)] for i in range(6)]).inv()
G = []
for k, name in enumerate("ABC"):
    Y = sp.Matrix([[grid[i+2,j+2][k] for j in range(6)] for i in range(6)])
    K = Vinv*Y*Vinv.T
    g = sp.Poly.from_dict({(a,b): K[a,b] for a in range(6) for b in range(6)
                           if K[a,b]}, (s,t), domain=sp.ZZ)
    G.append(g)
    print(name, "rows indexed by s exponent, entries ascending in t exponent:",
          [[int(K[a,b]) for b in range(6)] for a in range(6)])

A, B, C = G
D = B*B-4*A*C
for p, q in [(2,2),(2,7),(7,2),(7,7),(8,11)]:
    triple = tuple(int(g.eval({s:p-2,t:q-2})) for g in G)
    if (p,q) not in grid:
        assert triple == compute(p,q,True)
    else:
        assert triple == grid[p,q]
    a,b,c = triple
    print("p,q; gamma; discriminant:", (p,q), triple, b*b-4*a*c)

def cert(poly):
    coeff = poly.coeffs()
    return {"terms": len(coeff), "degree": poly.total_degree(),
            "constant": poly.coeff_monomial(1), "min_nonzero": min(coeff),
            "negative_terms": sum(1 for c in coeff if c < 0)}

print("shifted discriminant:", cert(D))
if min(D.coeffs()) < 0:
    for label, expr in [("p>=q>=2", D.as_expr().subs(s,s+t)),
                        ("q>=p>=2", D.as_expr().subs(t,t+s))]:
        print(label, cert(sp.Poly(expr,s,t)))
    for q in [2,3,4,5,6,7,10,20,100,1000]:
        f = sp.Poly(D.as_expr().subs(t,q-2),s)
        print("q, Delta(2,q), isolating intervals in s=p-2 >= 0:",
              q, f.eval(0), f.intervals(inf=0,eps=sp.Rational(1,100)))
```
