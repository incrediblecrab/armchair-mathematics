```python
from itertools import accumulate
from math import comb
import sympy as sp

def gammas(R, m):
    B, w, out = [[1]], [1], [None]
    for r in range(1, R + 1):
        a = 1 + (r - 1)*m
        w = [a*v + u for v, u in zip(w + [0], [0] + w)]
        h, delta = [0]*r, [0]*(r + 1)
        for j, b in enumerate(B):
            d = r - j
            for k, c in enumerate(b):
                v = w[j]*c
                h[k] += v                     # first Mobius step has no J
                if d > 1:
                    delta[k + 1] += v
                    delta[k + d] -= v          # multiply by x + ... + x^(d-1)
        b = list(accumulate(delta[:-1]))
        B.append(b)
        h = [u + v for u, v in zip(h, b)]
        assert h == h[::-1] and h[0] == w[0]
        g = []
        for k in range((r - 1)//2 + 1):
            c = h[k]
            g.append(c)
            for i in range(r - 2*k):
                h[k + i] -= c*comb(r - 1 - 2*k, i)
        assert not any(h)
        out.append(tuple(g))
    return out

def sign_at(p, n, q):
    # Sign at -n/2^q, clearing only a positive denominator.
    z = p[-1]
    for i, c in enumerate(reversed(p[:-1]), 1):
        z = -n*z + (c << (q*i))
    return (z > 0) - (z < 0)

def separators(polys, r):
    # d successive sign changes certify d distinct, strictly negative roots.
    d = len(polys[0]) - 1
    assert all(p[0] > 0 for p in polys)
    points, want = [(0, 0)], -1
    for e in range(-2*r - 4, 2*r.bit_length() + 8):
        for a in range(8, 16):
            n, q = a << max(e - 3, 0), max(3 - e, 0)
            if all(sign_at(p, n, q) == want for p in polys):
                points.append((n, q))
                want = -want
                if len(points) == d + 1:
                    return points
    return points

R, K = 32, 72
graph = gammas(K, 1)
assert graph[7] == tuple(14*c for c in (360, 10537, 29766, 6120))
graph_misses = [r for r in range(8, K + 1)
                if len(separators([graph[r]], r)) != len(graph[r])]
print("K_n, n=9..%d; inconclusive ranks:" % (K + 1), graph_misses, flush=True)

# deg_m Gamma_r <= r-1: w(i,j) has degree <= i-j, and the final
# jump to j=0 saves one degree because the h=0 factor is t+1.
# Hence r values suffice for an exact Newton expansion in m-3.
table = [gammas(R, m) for m in range(3, R + 3)]
uniform, misses, witness = [], [], {}
for r in range(6, R + 1):
    row = [table[i][r] for i in range(r)]
    diff = []
    while row:
        diff.append(row[0])
        row = [tuple(y - x for x, y in zip(a, b)) for a, b in zip(row, row[1:])]
    # Gamma_r(t;3+s) = sum_k binom(s,k)*diff[k](t).
    # Common strict signs thus work for EVERY integer s>=0.
    pts = separators(diff, r)
    if len(pts) == len(diff[0]):
        uniform.append(r)
        if r in (6, 8, 12, 20, R):
            witness[r] = [str(sp.Rational(-n, 1 << q)) for n, q in pts]
    else:
        misses.append((r, len(pts) - 1, len(diff[0]) - 1))
print("All integer m>=3 certified, ranks:", uniform)
print("Inconclusive uniform sign charts (rank, changes found, degree):", misses)
for r, pts in witness.items():
    print("Uniform separators starting at t=0, rank", r, pts)

t = sp.symbols("t")
def variations(vals):
    signs = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

for r, m in ((6, 3), (8, 1), (9, 3), (12, 5)):
    g = graph[r] if m == 1 else table[m - 3][r]
    f = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ).sqf_part()
    st = f.sturm()
    left = variations([p.LC()*(-1)**p.degree() for p in st])
    right = variations([p.eval(0) for p in st])
    print("(r,m)", (r,m), "gamma ascending", g, "square-free degree", f.degree(),
          "V(-inf),V(0)", (left,right), "negative-root deficit", f.degree()-left+right)
```
