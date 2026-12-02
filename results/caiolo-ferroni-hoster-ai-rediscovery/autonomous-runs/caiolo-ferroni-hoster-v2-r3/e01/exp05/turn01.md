```python
from itertools import combinations
from math import comb, factorial
import sympy as s

x, t, h = s.symbols("x t h")
A = [[1]]
for n in range(1, 13):
    a = A[-1] + [0]
    A.append([(k+1)*a[k] + ((n-k)*a[k-1] if k else 0) for k in range(n)])

def uniform(r, p):
    b = [comb(p-1, r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(p, j)*comb(p-j-1, r-j-1)
        for k, a in enumerate(A[j]):
            for i in range(1, r-j):
                b[k+i] += w*a
    return b

def gamma(b):
    d = len(b)-1
    v = b.copy()
    g = []
    for i in range(d//2+1):
        c = v[i]
        g.append(c)
        for k in range(d-2*i+1):
            v[k+i] -= c*comb(d-2*i, k)
    assert not any(v)
    return g

def poly(b, z):
    return s.Poly.from_list(b[::-1], z)

# Independent application of Definitions 2.4, 2.8 and 3.1 to a small example.
def incidence(r, p, hh):
    subsets = list(combinations(range(p), r))
    excluded = [u for u in subsets if sum(u) % p == 0][:hh]
    bases = [sum(1 << i for i in u) for u in subsets if u not in excluded]
    rank = [max((v & b).bit_count() for b in bases) for v in range(1 << p)]
    flats = sorted((v for v in range(1 << p) if all(
        rank[v | (1 << i)] > rank[v] for i in range(p) if not v & (1 << i))),
        key=lambda v: (rank[v], v))
    mu, H = {}, {0: s.Poly(1, x)}
    for v in flats:
        for u in flats:
            if u & v != u:
                continue
            if u == v:
                mu[u,v] = 1
                continue
            ws = [w for w in flats if u & w == u and w & v == w and w != v]
            mu[u,v] = -sum(mu[u,w] for w in ws)
            d = rank[v]-rank[u]
            b = [0]*(d+1)
            for w in ws+[v]:
                b[rank[w]-rank[u]] += (-1)**d * mu[u,w]
            reduced = poly(b, x).exquo(s.Poly(x-1, x))
            H[v] = H.get(v, s.Poly(0, x)) + H[u]*reduced
    return excluded, H[flats[-1]]

def variations(seq):
    a = [int(s.sign(c)) for c in seq if c != 0]
    return sum(u != v for u,v in zip(a, a[1:]))

excluded, sample = incidence(5, 7, 3)
assert sample == poly([u-3*a for u,a in zip(uniform(5,7), A[5])], x)
st = sample.sqf_part().sturm()
print("Definition-level sample (5,7,3):", excluded, sample.as_expr(),
      "Sturm V(-inf),V(0):", variations([q.LC()*(-1)**q.degree() for q in st]),
      variations([q.eval(0) for q in st]))

# Q[m,k] enumerates permutations on m letters with first letter k+1
# and stable descent set; N also forbids a descent in the first position.
Q = {1: [s.Poly(1,t)]}
N = {1: [s.Poly(1,t)]}
zero, T = s.Poly(0,t), s.Poly(t,t)
for m in range(2, 13):
    N[m] = [sum(Q[m-1][k:], zero) for k in range(m)]
    Q[m] = [N[m][k] + T*sum(N[m-1][:k], zero) for k in range(m)]

def disc_pencil(g, a):
    # Degree in h is at most 2*deg_t-2. Interpolate at nonpositive h,
    # where the t-degree does not drop.
    D = 2*(len(g)-1)-2
    vals = [poly([b+i*c for b,c in zip(g,a)], t).discriminant()
            for i in range(D+1)]
    f, prod = 0, 1
    for j in range(D+1):
        f += vals[0]*prod/factorial(j)
        vals = [v-u for u,v in zip(vals, vals[1:])]
        prod *= -h-j
    return s.Poly(f, h, domain=s.QQ)

pairs = integers = 0
crossings = []
for r in range(5, 13):
    a = gamma(A[r])
    assert poly(a,t) == sum(N[r], zero)
    for pp in s.primerange(r+1, 32):
        p = int(pp)
        H = comb(p,r)//p
        g = gamma(uniform(r,p))
        w = [comb(p-1-k,r-1-k) for k in range(r)]
        assert poly(g,t) == sum((w[k]*N[r][k] for k in range(r)), zero)
        for z in [0,H]:
            G = poly([b-z*c for b,c in zip(g,a)], t)
            weights = [sum(w[:k+1])-(k+1)*z for k in range(r-1)]
            assert min(weights) > 0
            assert G == sum((v*q for v,q in zip(weights,Q[r-1])), zero)
            assert all(c > 0 for c in G.all_coeffs())
        disc = disc_pencil(g,a)
        if (r,p) == (5,7):
            print("Sample gamma pencil:", poly(g,t).as_expr()-h*poly(a,t).as_expr(),
                  "discriminant:", disc.as_expr(), "admissible h:", (1,H))
        if disc.count_roots(0,H):
            crossings.append((r,p,H,disc.intervals(inf=0,sup=H)))
        pairs += 1
        integers += H
print("Ranks 5..12, primes r<p<=31: pairs =", pairs,
      "admissible integer triples =", integers,
      "gamma discriminant crossings on closed real parameter intervals =", crossings)
```
