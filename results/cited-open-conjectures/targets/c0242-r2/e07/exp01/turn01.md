```python
from collections import Counter
from hashlib import sha256
from math import comb, factorial
from time import monotonic
import sympy as sp
from sympy.polys.euclidtools import dup_resultant

K, G = sp.symbols("k g")
start = monotonic()
digest = sha256()
zero_resultants, hits = [], []

def terms(w, u):
    rows = []
    for i in range(w + 1):
        a = [1]
        for c in [2*w + 2*u + 1 - h for h in range(i)] + list(range(i+1, w+1)):
            a = [l + c*r for l, r in zip(a + [0], [0] + a)]
        t = 2*(w + u - i) + 1
        b = [(-1)**i * t * v for v in a]
        rows.append((b, [t*t*v for v in b]))
    return rows

def trim(a):
    i = next((i for i, v in enumerate(a) if v), len(a))
    return a[i:]

def specialize(rows, B):
    return tuple(trim([sum(col) for col in zip(*(rows[i][j] for i in B))])
                 for j in (0, 1))

def resultant(f, h, d, e):
    # Specialize the generic Sylvester determinant, even at a degree drop.
    if d == 0:
        return (f[0] if f else 0)**e
    if e == 0:
        return (h[0] if h else 0)**d
    m, n = len(f)-1, len(h)-1
    if not f or not h or (m < d and n < e):
        return 0
    if m >= n:
        r = int(dup_resultant(f, h, sp.ZZ))
    else:
        r = (-1)**(m*n) * int(dup_resultant(h, f, sp.ZZ))
    if m < d:
        r *= ((-1)**e * h[0])**(d-m)
    if n < e:
        r *= f[0]**(e-n)
    return r

def roots_from_values(vals, extra):
    # Newton interpolation, then certify the infinite integer tail by signs.
    D = len(vals)-1
    front, back, row = [], [], vals
    while row:
        front.append(row[0])
        back.append(row[-1])
        row = [b-a for a, b in zip(row, row[1:])]
    while front and front[-1] == 0:
        front.pop()
        back.pop()
    assert sum(back) == extra
    assert all(c % factorial(i) == 0 for i, c in enumerate(front))
    if not front:
        return front, None, None
    roots = [u for u, v in enumerate(vals) if v == 0]
    sign = 1 if front[-1] > 0 else -1
    u = D
    while any(sign*b < 0 for b in back):
        for i in range(len(back)-2, -1, -1):
            back[i] += back[i+1]
        u += 1
        if back[0] == 0:
            roots.append(u)
        if u == D + 2048:
            p = sp.Poly(0, G, domain=sp.ZZ)
            for i in reversed(range(len(front))):
                p = p * sp.Poly(G-i, G) + front[i]//factorial(i)
            for (a, b), _ in p.intervals(eps=sp.Rational(1, 2), inf=u+1):
                for v in range(int(sp.ceiling(a)), int(sp.floor(b))+1):
                    if p.eval(v) == 0:
                        roots.append(v)
            return front, sorted(set(roots)), "isolation"
    return front, roots, u

def inspect(w, B, u, f, h):
    pf, ph = (sp.Poly.from_list(p or [0], gens=K, domain=sp.ZZ) for p in (f, h))
    assert not (pf.is_zero and ph.is_zero)
    common = sp.gcd(pf, ph)
    for z in common.ground_roots():
        if z.is_Integer and z >= 0:
            k = int(z)
            assert pf.eval(k) == ph.eval(k) == 0
            n = 2*(k+w+u)+1
            S = sorted({v for i in B for v in (k+i, n-k-i)})
            N = n-3
            diffs = tuple(sum((-1)**(N+s-v)*comb(N, v-s) for v in S if s <= v <= s+N)
                          for s in range(4))
            assert diffs == (0, 0, 0, 0)
            hit = (w, B, u, k, n, S, diffs, "constant" if len(S) == n+1 else "NONCONSTANT")
            hits.append(hit)
            print("common nonnegative roots:", hit, flush=True)

for w in range(3, 10):
    # Coefficient of k^a in P_j has g-degree at most w+j-a.
    # Sylvester homogeneity gives deg_g Res <= e(w+1)+d(w+3)-de <= w(w+4).
    D = w*(w+4)
    grid = [terms(w, u) for u in range(D+2)]
    gaps, degrees, tails = Counter(), [], []
    count = with_roots = zeros = 0
    for inner in range(1 << (w-1)):
        B = (0,) + tuple(i for i in range(1, w) if inner >> (i-1) & 1) + (w,)
        if len(B) < 4:
            continue
        count += 1
        pairs = [specialize(rows, B) for rows in grid]
        d, e = (max(len(pair[j])-1 for pair in pairs) for j in (0, 1))
        assert min(d, e) >= 0 and d+e > 0
        vals = [resultant(f, h, d, e) for f, h in pairs]
        front, roots, tail = roots_from_values(vals[:-1], vals[-1])
        digest.update(f"{w}:{inner}:{','.join(map(str, front))}\n".encode())
        if roots is None:
            zero_resultants.append((w, B))
            zeros += 1
            continue
        degrees.append(len(front)-1)
        tails.append(tail)
        with_roots += bool(roots)
        gaps.update(roots)
        for u in roots:
            f, h = pairs[u] if u < len(pairs) else specialize(terms(w, u), B)
            inspect(w, B, u, f, h)
    print("width", w, "masks", count, "identically zero", zeros,
          "nonzero degree range", (min(degrees), max(degrees)) if degrees else None,
          "masks with g roots", with_roots, "g histogram", sorted(gaps.items()),
          "max sign-tail start", max((u for u in tails if isinstance(u, int)), default=None),
          "isolation fallbacks", tails.count("isolation"), flush=True)

print("Identically zero resultants requiring component analysis:", zero_resultants)
print("Specialized hits:", len(hits), "nonconstant:", sum(h[-1] == "NONCONSTANT" for h in hits))
print("SHA256 of exact Newton coefficient records:", digest.hexdigest())
print("seconds:", round(monotonic()-start, 2))
```
