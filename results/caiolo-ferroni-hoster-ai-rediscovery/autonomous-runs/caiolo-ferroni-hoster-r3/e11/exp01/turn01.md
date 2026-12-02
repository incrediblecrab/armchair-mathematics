```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial
import numpy as np
import sympy as sp

u, z = sp.symbols("u z")  # u = t - 2
AB = list(combinations_with_replacement(range(4), 2))
CD = list(product(range(4), repeat=2))
ranks = range(7, 11)

def ranks_of(mask):
    return [i + 1 for i in range(mask.bit_length()) if mask & (1 << i)]

def splits(mask, p, q):
    # A repeated projected rank forces a repeated flat. Both tops are unique.
    states = {(0, 0, 0, 0): 1}
    for h in ranks_of(mask):
        nxt = Counter()
        for (i, j, L, R), w in states.items():
            for a in range(max(i, h-q), min(p, h-j) + 1):
                b = h-a
                ll = L | (1 << (a-1)) if 0 < a < p else L
                rr = R | (1 << (b-1)) if 0 < b < q else R
                nxt[a, b, ll, rr] += w
        states = nxt
    out = Counter()
    for (_, _, L, R), w in states.items():
        out[L, R] += w
    return out

def leaf(mask):
    # Number of flags = w * binom(n,k), choosing the largest proper subset first.
    seq = [0] + ranks_of(mask)
    w = 1
    for a, b in zip(seq, seq[1:]):
        w *= comb(b, a)
    return seq[-1], w

def branch(p, q, cap):
    mat = np.zeros((1 << (cap-1), p*q), dtype=object)
    for m in range(len(mat)):
        for (L, R), w in splits(m, p, q).items():
            i, v = leaf(L)
            j, s = leaf(R)
            mat[m, i*q+j] += w*v*s
    return mat

A, B = branch(3, 3, 5), branch(3, 4, 6)
flags = np.zeros((512, 16, 32), dtype=object)
for m in range(512):
    for (L, R), w in splits(m, 5, 6).items():
        flags[m, L, R] = w

# Subset Möbius inversion: flag f -> flag h. All four outer caps use
# the same proper flags at the ranks they retain.
beta = flags.copy()
for i in range(9):
    for m in range(512):
        if m & (1 << i):
            beta[m] -= beta[m ^ (1 << i)]

tensor = {}
for r in ranks:
    full = (1 << (r-1)) - 1
    W = np.zeros(((r-1)//2+1, 16, 32), dtype=object)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            W[S.bit_count()] += beta[full ^ S]
    tensor[r] = [A.T @ v @ B for v in W]

def pair_values(p, q, choices, t):
    e = (0, 1, t, t*t)
    return np.array([[comb(p+e[a], i)*comb(q+e[b], j)
                      for i in range(p) for j in range(q)]
                     for a, b in choices], dtype=object)

# Each flag uses at most (2,2,2,3) in the four leaf binomial indices.
# Thus deg_t <= 18 and 2!^3*3! = 48 clears all monomial denominators.
values = {r: [] for r in ranks}
for t in range(2, 22):
    a = pair_values(3, 3, AB, t)
    b = pair_values(3, 4, CD, t)
    for r in ranks:
        values[r].append([a @ v @ b.T for v in tensor[r]])

def interpolate(ys):
    ds = [48*int(y) for y in ys[:19]]
    newton = []
    for k in range(19):
        n, rem = divmod(ds[0], factorial(k))
        assert rem == 0
        newton.append(n)
        ds = [b-a for a, b in zip(ds, ds[1:])]
    co = []
    for k in reversed(range(19)):
        n = newton[k]
        co = ([n] if not co else
              [n-k*co[0]] + [co[j-1]-k*co[j] for j in range(1, len(co))] + [co[-1]])
    p = sp.Poly.from_list(co[::-1], u, domain=sp.ZZ)
    assert p.eval(19) == 48*ys[19]
    return p

def discriminant(g):
    if len(g) == 4:
        d, c, b, a = g
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    e, d, c, b, a = g
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    return (4*I**3-J**2).exquo_ground(27)

def admissible_roots(p):
    cs = p.all_coeffs()
    if p.eval(0) and (all(c >= 0 for c in cs) or all(c <= 0 for c in cs)):
        return [], True
    return [ab for ab, mult in p.intervals(inf=0, eps=sp.Rational(1, 4))], False

def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g, n):
    h = sp.Poly.from_list([p.eval(n) for p in reversed(g)], z, domain=sp.QQ)
    if h.is_zero:
        return None
    h = h.sqf_part()
    if h.eval(0) == 0:
        h = h.exquo(sp.Poly(z, z, domain=sp.QQ))
    seq = h.sturm()
    signs = [int(sp.sign(p.LC())) for p in seq]
    vm = variations([s*(-1)**p.degree() for s, p in zip(signs, seq)])
    v0 = variations([int(sp.sign(p.eval(0))) for p in seq])
    vp = variations(signs)
    return h.degree(), vm, v0, vp

bad, identically_zero = [], []
for r in ranks:
    D = (r-1)//2
    counts, results, degrees, signs = Counter(), Counter(), [], Counter()
    controls = {}
    for i, ab in enumerate(AB):
        for j, cd in enumerate(CD):
            key = ab+cd
            g = [interpolate([vs[k][i, j] for vs in values[r]]) for k in range(D+1)]
            disc = discriminant(g)
            critical = [g[-1], g[0], disc]
            if any(p.is_zero for p in critical):
                identically_zero.append((r, key, [k for k,p in enumerate(critical) if p.is_zero],
                                         [p.all_coeffs() for p in g]))
                continue
            degrees.append(tuple(p.degree() for p in critical))
            samples = {0}
            has_event = False
            for name, p in zip(("leading", "constant", "disc"), critical):
                intervals, same_sign = admissible_roots(p)
                counts[name + "_same_sign"] += int(same_sign)
                counts[name + "_admissible_roots"] += len(intervals)
                signs[name, int(sp.sign(p.eval(0)))] += 1
                for lo, hi in intervals:
                    has_event = True
                    # Includes every possible exceptional integer and a sample
                    # on each side whenever that open cell contains an integer.
                    samples.update(range(max(0, int(sp.floor(lo))-1), int(sp.floor(hi))+3))
            counts["families_with_events"] += int(has_event)
            for n in sorted(samples):
                s = sturm(g, n)
                results[s] += 1
                if s is None or s[1]-s[2] != s[0]:
                    bad.append((r, key, n+2, s, [p.eval(n)/48 for p in g]))
            if key in ((3,3,0,0), (0,3,3,0)):
                controls[key] = tuple(p.eval(1)/48 for p in g)
    print("rank", r, "canonical families", len(AB)*len(CD),
          "max degrees (LC,const,disc)", tuple(map(max, zip(*degrees))) if degrees else None,
          "parameter certificates", dict(counts), "signs at t=2", dict(signs),
          "Sturm (square-free degree excluding zero,V-,V0,V+)", dict(results),
          "t=3 controls (codes 0,1,2,3 mean 0,1,t,t^2)", controls, flush=True)

print("identically zero critical polynomials:", len(identically_zero), identically_zero[:3])
print("failed specializations:", len(bad), bad[:10])
```
