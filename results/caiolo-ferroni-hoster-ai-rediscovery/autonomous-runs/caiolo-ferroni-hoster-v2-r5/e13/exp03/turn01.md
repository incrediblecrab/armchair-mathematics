```python
from itertools import combinations
from math import comb, prod
import numpy as np
import sympy as sp

t = sp.symbols("t")
R = 15
sizes = [(2, 2, 8), (2, 5, 5), (4, 4, 4)]
common = ("123", "456", "157", "247", "168", "348", "269", "359")

def mask(labels):
    return sum(1 << (int(i) - 1) for i in labels)

def binomial_zeta(values, caps):
    grid = values.reshape(tuple(c + 1 for c in caps) + (values.shape[1],))
    for axis, cap in enumerate(caps):
        rows = np.moveaxis(grid, axis, 0)
        for i in range(cap, 0, -1):
            for j in range(i):
                weight = comb(i, j)
                if weight == 1:
                    rows[i] += rows[j]
                else:
                    rows[i] += weight * rows[j]

def compute(sizes789, pappus):
    caps = (1,) * 6 + sizes789
    shape = tuple(c + 1 for c in caps)
    dependent = {mask(s) for s in common}
    if pappus:
        dependent.add(mask("789"))
    rank = [min(3, s.bit_count()) - int(s in dependent) for s in range(512)]

    groups = [[] for _ in range(R + 1)]
    flats = 0
    for idx, u in enumerate(np.ndindex(shape)):
        s = sum(1 << i for i, n in enumerate(u) if n)
        if any(n == 1 and rank[s ^ (1 << i)] < rank[s]
               for i, n in enumerate(u)):
            continue
        groups[sum(u) - rank[s]].append(idx)  # dual corank
        flats += prod(comb(c, n) for c, n in zip(caps, u))
    groups = [np.array(g, dtype=np.intp) for g in groups]
    assert groups[0].tolist() == [0] and groups[R].tolist() == [prod(shape) - 1]

    # Solve B H* = Z in the column ending at the top flat (empty complement).
    # B_j=(-1)^j(1+...+x^j), Z_j=(-x)^j. Arrays contain exact integer coefficients.
    H = np.zeros((prod(shape), R + 1), dtype=object)
    for k, ids in enumerate(groups):
        H[ids, k] = (-1)**k
    for l in range(R):
        width = max(1, l)
        assert not H[groups[l], width:].any()
        subtotal = np.zeros((prod(shape), width), dtype=object)
        subtotal[groups[l]] = H[groups[l], :width]
        binomial_zeta(subtotal, caps)
        for k in range(l + 1, R + 1):
            ids = groups[k]
            gap = k - l
            term = subtotal[ids]
            if gap % 2 == 0:
                term = -term
            for j in range(gap + 1):
                H[ids, j:j + width] += term

    h = list(map(int, H[groups[R][0]]))
    assert h.pop() == 0 and h == h[::-1]
    # Independent constant-term check: T_primal(0,1), summing independent sets.
    expected = sum((-1)**(3 - k) * prod(caps[i] for i in I)
                   for k in range(4) for I in combinations(range(9), k)
                   if rank[sum(1 << i for i in I)] == k)
    assert h[0] == expected

    rem = h.copy()
    gamma = []
    for i in range(8):
        g = rem[i]
        gamma.append(g)
        for j in range(15 - 2*i):
            rem[i+j] -= g * comb(14 - 2*i, j)
    assert not any(rem)
    G = sp.Poly.from_list(gamma[::-1], t, domain=sp.QQ)
    return G, gamma, sum(map(len, groups)), flats

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

results = []
brackets = []
for sizes789 in sizes:
    pair = []
    for pappus in (True, False):
        name = "Pappus" if pappus else "non-Pappus"
        G, gamma, profiles, flats = compute(sizes789, pappus)
        Q = G.sqf_part()
        sturm = Q.sturm()
        vm = variations([p.LC() * (-1)**p.degree() for p in sturm])
        v0 = variations([p.eval(0) for p in sturm])
        vp = variations([p.LC() for p in sturm])
        intervals = G.intervals(eps=sp.Rational(1, 10**12))
        print(sizes789, name, "profiles/flats", (profiles, flats),
              "gamma ascending", gamma, "squarefree degree", Q.degree(),
              "Sturm (-inf,0,+inf)", (vm, v0, vp), flush=True)
        if G.eval(0) != 0 and vm-v0 == G.degree() == 7:
            brackets.append([box for box, mult in intervals])
        else:
            print("Exact real-root isolators with multiplicities:", intervals, flush=True)
        results.append(G)
        pair.append(gamma)
    delta = [b-a for a, b in zip(*pair)]
    assert delta[0] == prod(sizes789)
    print("non-Pappus minus Pappus gamma:", delta, flush=True)

if len(brackets) == 6:
    cuts = []
    for i in range(6):
        lo = max(boxes[i][1] for boxes in brackets)
        hi = min(boxes[i+1][0] for boxes in brackets)
        if lo >= hi:
            break
        for b in range(1, 1000001):
            a = sp.ceiling(b*hi) - 1
            if a > b*lo:
                cuts.append(sp.Rational(a, b))
                break
    if len(cuts) == 6:
        margins = [min((-1)**(6-i) * c.q**7 * G.eval(c) for G in results)
                   for i, c in enumerate(cuts)]
        assert all(m > 0 for m in margins)
        print("Common rational cuts:", cuts)
        print("Minimum signed denominator-cleared values:", margins)
    for i, sizes789 in enumerate(sizes):
        p, n = brackets[2*i:2*i+2]
        print(sizes789, "ordered negative gamma-root shifts P -> non-P:",
              ["right" if a[1] < b[0] else "left" if b[1] < a[0] else "unresolved"
               for a, b in zip(p, n)])
```
