```python
from collections import Counter
from functools import cache
from itertools import product
import sympy as sp

z = sp.Symbol("z")
scale = 10**9

@cache
def hyperplanes(t):
    w, a, b, c = t
    # Basis blocks: intersection, A-only, B-only, complement of A+B inside W.
    dims = (c, a-c, b-c, w-a-b+c)
    out = Counter()
    for hits in product((0, 1), repeat=4):
        if not any(hits):
            continue
        mult = 1
        for dim, hit in zip(dims, hits):
            if hit:
                mult *= (1 << dim) - 1
        if mult:
            i, j, k, _ = hits
            out[w-1, a-(i or j), b-(i or k), c-i] += mult
    assert sum(out.values()) == (1 << w) - 1
    return tuple(out.items())

@cache
def subspaces(t, k):
    w = t[0]
    if w == k:
        return ((t, 1),)
    out = Counter()
    for h, m in hyperplanes(t):
        for s, v in subspaces(h, k):
            out[s] += m*v
    # Each k-space is in exactly this many hyperplanes of W.
    divisor = (1 << (w-k)) - 1
    assert all(v % divisor == 0 for v in out.values())
    return tuple((s, v//divisor) for s, v in out.items())

def spanned(t):
    w, a, b, c = t
    return w == 0 or (max(a, b) < w and not (a == b == w-1 and c < a))

@cache
def flat_counts(t, k):
    return tuple((s, m) for s, m in subspaces(t, k) if spanned(s))

@cache
def flags(t, mask):
    if not mask:
        return 1
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum(m * flags(s, rest) for s, m in flat_counts(t, k))

def gamma(t, r):
    R = r-1
    full = (1 << R)-1
    beta = [flags(t, mask) for mask in range(full+1)]
    assert beta[1] == (1 << t[0]) - (1 << t[1]) - (1 << t[2]) + (1 << t[3])
    for j in range(R):
        bit = 1 << j
        for mask in range(full+1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    assert min(beta) >= 0
    g = [0]*(R//2+1)
    for S in range(1 << (R-1)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def certify(t, r):
    G = gamma(t, r)
    Q = G.sqf_part()
    chain = Q.to_field().sturm()
    vminus = variations([sp.sign(p.LC())*(-1)**p.degree() for p in chain])
    vzero = variations([sp.sign(p.TC()) for p in chain])
    vplus = variations([sp.sign(p.LC()) for p in chain])
    boxes = []
    for (lo, hi), multiplicity in Q.intervals(eps=sp.Rational(1, scale**2)):
        boxes.append((int(sp.floor(scale*lo)), int(sp.ceiling(scale*hi))))
    assert len(boxes) == vminus-vplus
    gaps = [(boxes[i+1][0]-boxes[i][1], boxes[i+1][1]-boxes[i][0])
            for i in range(len(boxes)-1)]
    closest = min(enumerate(gaps, 1), key=lambda item: item[1][0]) if gaps else None
    print("type,r", t, r, "degree/sqf_degree", (G.degree(), Q.degree()),
          "V(-inf,0,+inf)", (vminus, vzero, vplus),
          "gamma root boxes * 10^9", boxes, "closest gap (index, bounds * 10^9)", closest)
    if t[0] == 10 or vminus-vzero < Q.degree():
        print("G ascending", list(reversed(G.all_coeffs())))
    return G

cases = [((10, 8, 7, c), 9) for c in (5, 6)]
for n in (11, 12):
    for codB in (3, 4):
        a, b = n-2, n-codB
        for c in range(max(0, a+b-n), min(a, b)):
            for r in (9, 11):
                cases.append(((n, a, b, c), r))
results = {(t, r): certify(t, r) for t, r in cases}
print("completed", len(results), "profiles")
```
