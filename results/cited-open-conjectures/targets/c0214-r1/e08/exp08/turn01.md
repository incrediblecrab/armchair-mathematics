```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb, factorial
from fractions import Fraction
from collections import Counter

blocks = {"A": "UUBDED", "B": "UUEDBD"}

def shape(word):
    w = "UUU" + "".join(blocks[x] for x in word)
    parts = list(zip(range(len(w), 0, -1), w))
    return (tuple(n for n, x in parts if x in "UB"),
            tuple(n for n, x in parts if x in "DB"))

def geometry(lam, mu):
    cells = {(i, i+d) for i, a in enumerate(lam)
             for d in range(mu[i] if i < len(mu) else 0, a)}
    height = {}
    for i, j in sorted(cells):
        height[i, j] = 1 + max(height.get((i-1, j), 0), height.get((i, j-1), 0))
    diag = [tuple(sorted(i for i, j in cells if j-i == d)) for d in range(lam[0])]
    return len(cells), max(height.values()), diag

@cache
def paths(dx, dy):
    return comb(dx + dy, dx) if min(dx, dy) >= 0 else 0

@cache
def pair_entry(a, b, gap, e):
    if e < 0:
        return 0
    # Sum over two strictly ordered free starting heights.
    inc = paths(a, e)*paths(b, e+gap)*((a+1)*gap + e*(a-b))
    return pair_entry(a, b, gap, e-1) + inc//((a+1)*(b+1))

def pf_count(lam, mu, t):
    r, s = len(lam), len(mu)
    assert r == s+3
    # Each row is an east/north path, with entry f in row i (one-based)
    # represented by an east step at height f+i. Fixed sources: (mu_i,i).
    # Main-diagonal rows take their first east step at a free height, then
    # start at x=1. All sinks are (lambda_i,t-1+i).
    n = r+s+1
    E = [2*i if i < s else s+i for i in range(r)]
    M = [[0]*n for _ in range(n)]
    for i, v in enumerate(lam):
        u = E[i]
        e = t+i-s-1
        M[u][-1] = paths(v, e)
        for j, b in enumerate(mu):
            f = 2*j+1
            z = paths(v-b, t-1+i-j)
            if u < f:
                M[u][f] = z
            else:
                M[f][u] = -z
        for j in range(i+1, r):
            M[u][E[j]] = pair_entry(v-1, lam[j]-1, j-i, e)
    prev = 1
    for k in range(0, n-4, 2):
        X, Y = M[k:k+2]
        pivot = X[k+1]
        assert pivot > 0
        for i in range(k+2, n-1):
            R, xi, yi = M[i], X[i], Y[i]
            for j in range(i+1, n):
                R[j] = (pivot*R[j]-xi*Y[j]+yi*X[j])//prev
        prev = pivot
    a, b, c, d = range(n-4, n)
    p = M[a][b]*M[c][d]-M[a][c]*M[b][d]+M[a][d]*M[b][c]
    assert p % prev == 0
    return p//prev

@cache
def transitions(t, p, q, offset):
    old = list(combinations_with_replacement(range(t), p))
    new = list(combinations_with_replacement(range(t), q))
    return tuple(tuple(i for i, x in enumerate(old)
                       if all((not 0 <= j+offset < p or x[j+offset] <= v)
                              and (not 0 <= j+offset+1 < p or v <= x[j+offset+1])
                              for j, v in enumerate(y)))
                 for y in new)

def diagonal_count(diag, t):
    v = [1]*comb(t+len(diag[0])-1, len(diag[0]))
    for x, y in zip(diag, diag[1:]):
        assert x and y
        tr = transitions(t, len(x), len(y), y[0]-x[0])
        v = [sum(v[i] for i in row) for row in tr]
    return sum(v)

def mul_linear(poly, c):
    return [c*poly[0]] + [poly[i-1]+c*poly[i] for i in range(1, len(poly))] + [poly[-1]]

def analyze(word):
    lam, mu = shape(word)
    m, h, diag = geometry(lam, mu)
    assert m == 6+25*len(word)
    d, fac = m-h, factorial(m)
    vals = [pf_count(lam, mu, t) for t in range(1, d+3)]
    assert vals[:4] == [diagonal_count(diag, t) for t in range(1, 5)]
    # m! times Q has integer coefficients: m! clears the order polynomial's
    # denominators, and the divisor is monic. Keep the last value held out.
    y = []
    for t, v in enumerate(vals, 1):
        den = factorial(t+h-1)//factorial(t-1)
        u, rem = divmod(fac*v, den)
        assert not rem
        y.append(u)
    held = y.pop()
    newton = []
    while y:
        a, rem = divmod(y[0], factorial(len(newton)))
        assert not rem
        newton.append(a)
        y = [b-a for a, b in zip(y, y[1:])]
    q = [newton[-1]]
    for i in range(d-1, -1, -1):
        q = mul_linear(q, -(i+1))
        q[0] += newton[i]
    assert sum(c*(d+2)**i for i, c in enumerate(q)) == held
    L = Fraction(factorial(h-1)*q[0], fac)
    pol = q
    for j in range(h):
        pol = mul_linear(pol, j)
    assert pol[0] == 0 and Fraction(pol[1], fac) == L and sum(pol) == fac
    if word == "AB":
        assert (lam, mu) == ((15,14,13,12,11,10,6,5,2), (10,9,7,3,2,1))
        print("starter", word, "m,h,interpolation_nodes", m,h,d+1,
              "counts[1:5]", vals[:5], "L", L, flush=True)
    neg = [(j, Fraction(c, fac)) for j, c in enumerate(pol) if c < 0]
    if neg:
        print("NEGATIVE", word, lam, mu, "m,h", m,h, "coefficients", neg,
              "Omega(1),...,Omega(m-h+2)", vals, flush=True)
    return h, tuple(map(len, diag)), L, Counter((c>0)-(c<0) for c in pol[1:])

for k in range(2, 6):
    words = ["".join(w) for w in product("AB", repeat=k)]
    if k == 2:
        words.remove("AB")
        words.insert(0, "AB")
    results = [analyze(w) for w in words]
    ls = [r[2] for r in results]
    print("k", k, "words", len(words), "m", 6+25*k,
          "height_counts", dict(Counter(r[0] for r in results)),
          "profiles", len({r[1] for r in results}),
          "linear_signs", dict(Counter((z>0)-(z<0) for z in ls)),
          "L_range", str(min(ls)), str(max(ls)),
          "all_positive_degree_signs", dict(sum((r[3] for r in results), Counter())),
          flush=True)
```
