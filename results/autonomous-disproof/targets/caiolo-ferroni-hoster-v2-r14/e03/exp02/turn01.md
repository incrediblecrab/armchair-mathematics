```python
from itertools import product
from math import comb, prod

import numpy as np
import sympy as sp

z = sp.Symbol("z")
base_lines = ("123", "456", "157", "247", "168", "348", "269", "359")

def seed_ranks(pappus):
    lines = base_lines + (("789",) if pappus else ())
    masks = {sum(1 << (int(c) - 1) for c in line) for line in lines}
    return [2 if m in masks else min(3, m.bit_count()) for m in range(512)]

def binomial_zeta(values, shape):
    # Output at f sums values at g <= f with weight prod_i binom(f_i,g_i).
    a = values.reshape(shape + (values.shape[1],)).copy()
    for i, size in enumerate(shape):
        v = np.moveaxis(a, i, 0)
        for h in range(size - 1, 0, -1):
            for g in range(h):
                w = comb(h, g)
                if w == 1:
                    v[h] += v[g]
                else:
                    v[h] += w * v[g]
    return a.reshape(values.shape)

def variations(signs):
    signs = [a for a in signs if a]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def compute(s, t, pappus):
    mult = (1,) * 6 + (s, s, t)
    shape = tuple(v + 1 for v in mult)
    ntypes = prod(shape)
    r = sum(mult) - 3
    coords = np.indices(shape).reshape(9, ntypes)
    support = sum((coords[i] < mult[i]).astype(int) << i for i in range(9))
    seed = seed_ranks(pappus)
    ranks = (coords.sum(axis=0) - 3 + np.take(seed, support)).reshape(shape)
    flat = np.ones(shape, dtype=bool)
    for axis in range(9):
        v = np.moveaxis(flat, axis, 0)
        v[:-1] &= np.diff(np.moveaxis(ranks, axis, 0), axis=0) > 0
    by_rank = [np.flatnonzero(flat & (ranks == k)) for k in range(r + 1)]
    assert by_rank[0].tolist() == [0] and by_rank[r].tolist() == [ntypes - 1]

    # Proposition 4.6, collecting contributions by the lower flat's rank.
    F = np.zeros((ntypes, r + 1), dtype=object)
    F[0, 0] = 1
    H = np.zeros(r + 1, dtype=object)
    for k in range(r):
        layer = np.zeros((ntypes, k + 1), dtype=object)
        layer[by_rank[k]] = F[by_rank[k], :k + 1]
        lower = binomial_zeta(layer, shape)
        H[r-k:] += (-1)**(r-k) * lower[-1]  # Proposition 4.7
        for j in range(k + 1, r + 1):
            ids = by_rank[j]
            term = lower[ids]
            if (j-k) % 2 == 0:
                term = -term
            acc = F[ids, :j+1]
            for shift in range(j-k+1):
                acc[:, shift:shift+k+1] += term
            F[ids, :j+1] = acc
    H += F[-1]
    assert H[-1] == 0
    H = list(map(int, H[:-1]))
    assert H == H[::-1]

    # Independent constant check: spanning sets in the dual are precisely
    # complements of independent sets in the parallel extension.
    const = sum((-1)**(3-m.bit_count()) *
                prod(mult[i] for i in range(9) if m & (1 << i))
                for m in range(512) if seed[m] == m.bit_count())
    assert H[0] == const

    L = r - 1
    rem = H.copy()
    gamma = []
    for j in range(L//2 + 1):
        a = rem[j]
        gamma.append(a)
        for i in range(L - 2*j + 1):
            rem[j+i] -= a * comb(L - 2*j, i)
    assert not any(rem)
    P = sp.Poly.from_list(gamma[::-1], z, domain=sp.QQ)
    G = P.exquo(P.gcd(P.diff()))
    chain = G.sturm()
    vminus = variations([sp.sign(q.LC()) * (-1)**q.degree() for q in chain])
    vzero = variations([sp.sign(q.nth(0)) for q in chain])
    return flat, gamma, H, (P.degree(), G.degree(), vminus, vzero)

groups = {}
hits = []
print("s t seed | gamma (constant first) | degGamma degG V(-inf) V(0)", flush=True)
for s, t in product(range(1, 4), range(1, 6)):
    pair = []
    for pappus in (True, False):
        name = "P" if pappus else "N"
        flat, gamma, H, cert = compute(s, t, pappus)
        pair.append((flat, gamma))
        groups.setdefault(3 + 2*s + t, []).append(gamma)
        print(s, t, name, gamma, cert, flush=True)
        d, dg, a, b = cert
        if a - b != dg or gamma[0] == 0:
            hits.append((s, t, name, H, cert))
    (fp, gp), (fn, gn) = pair
    assert np.count_nonzero(fp & ~fn) == s*s*t - (s-1)**2*(t-1)
    assert np.count_nonzero(fn & ~fp) == 6*s*s*t
    assert gn[0] - gp[0] == s*s*t
print("Deficits or endpoint exceptions:", hits)

# Look for a short certificate shared by both seeds and all cases of a rank.
# Every listed interior point must have the prescribed sign for every gamma.
def sign_at(coeff, point):
    a, b = map(int, sp.fraction(point))
    d = len(coeff) - 1
    value = sum(c * a**i * b**(d-i) for i, c in enumerate(coeff))
    return (value > 0) - (value < 0)

for r, polys in sorted(groups.items()):
    d = (r - 1)//2
    if not all(len(g) == d+1 and g[0] > 0 and g[-1] > 0 for g in polys):
        continue
    for mantissas in ((1,), tuple(sp.Rational(i, 8) for i in range(8, 16))):
        points = sorted({-m * sp.Integer(2)**e for m in mantissas
                         for e in range(-40, 41)}, reverse=True)
        separators = []
        for x in points:
            if len(separators) == d-1:
                break
            wanted = (-1)**(len(separators) + 1)
            if all(sign_at(g, x) == wanted for g in polys):
                separators.append(x)
        if len(separators) == d-1:
            print("rank", r, "cases", len(polys),
                  "common separators from 0 toward -infinity:", separators)
            break
```
