```python
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import linprog

def C(k):
    return comb(2*k, k) // (k+1)

def run(n):
    full = (1 << n) - 1
    def rot(a):
        return ((a << 1) & full) | (a >> (n-1))

    contains = [0 if a & rot(a) else C(n-2-a.bit_count())
                for a in range(full+1)]
    w = contains.copy()
    for i in range(n):
        bit = 1 << i
        for a in range(full+1):
            if not (a & bit):
                w[a] -= w[a | bit]
    masks = [a for a in range(1, full+1) if w[a] > 0]
    star = C(n-3)
    assert min(w) >= 0 and w[0] == 0 and sum(w) == C(n-2)
    assert all(sum(w[a] for a in masks if a & (1 << i)) == star for i in range(n))

    pairs = [(1 << i) | (1 << ((i+2) % n)) for i in range(n)]
    d = {a: sum((a & p) == p for p in pairs) for a in masks}

    def images(a):
        b = sum(1 << ((-i) % n) for i in range(n) if a & (1 << i))
        for _ in range(n):
            yield a
            yield b
            a, b = rot(a), rot(b)

    imgs = {a: tuple(images(a)) for a in masks}
    orbits, idx = [], {}
    for a in masks:
        if a not in idx:
            orbit = sorted(set(imgs[a]))
            assert all(w[b] == w[a] for b in orbit)
            idx.update((b, len(orbits)) for b in orbit)
            orbits.append(orbit)

    # Every collection P of mutually disjoint masks gives sum_{A in P} x_A <= 1.
    # Average the inequalities, NOT the integer selection, over the dihedral group.
    cuts = {}
    def profile(P):
        v = [0]*len(orbits)
        for a in P:
            v[idx[a]] += 1
        return tuple(v)
    def add(P):
        cuts.setdefault(profile(P), P)

    for a in masks:
        add((a,))
    for a, b in combinations(masks, 2):
        if not (a & b):
            add((a, b))

    # Stronger integer-valid cuts: disjoint masks partitioning all centers.
    choices = {1 << i: [a for a in masks if a & (1 << i)] for i in range(n)}
    def partitions(rem, P):
        if not rem:
            add(P)
            return
        for a in choices[rem & -rem]:
            if (a & rem) == a:
                partitions(rem ^ a, P + (a,))
    partitions(full, ())

    # Sum all n required witness inequalities: -sum_A d(A)x_A <= -n.
    cols = list(cuts) + [tuple(-sum(d[a] for a in O) for O in orbits)]
    costs = [1]*len(cuts) + [-n]
    objective = [len(O)*w[O[0]] for O in orbits]
    res = linprog(costs, A_ub=-np.asarray(cols, dtype=float).T,
                  b_ub=-np.asarray(objective), bounds=(0, None), method="highs-ds")
    print(f"n={n} positive_masks={len(masks)} total={sum(w)} target={star+1}", flush=True)
    if not res.success:
        print("No certificate obtained:", res.message, flush=True)
        return

    # Floating point only suggests multipliers. Repair any rounding deficits
    # with singleton cuts, then verify the proof on EVERY original mask.
    q = [max(Fraction(0), Fraction(float(t)).limit_denominator(10**6)) for t in res.x]
    location = {v: j for j, v in enumerate(cols[:-1])}
    for i, O in enumerate(orbits):
        deficit = objective[i] - sum(t*v[i] for t, v in zip(q, cols) if t)
        if deficit > 0:
            q[location[profile((O[0],))]] += deficit

    G = 2*n
    cover = {a: -G*q[-1]*d[a] for a in masks}
    bound = -n*q[-1]
    cert = []
    for P, t in zip(cuts.values(), q[:-1]):
        if not t:
            continue
        assert t > 0 and all(not (a & b) for a, b in combinations(P, 2))
        for a in P:
            for b in imgs[a]:
                cover[b] += t
        bound += t
        cert.append((P, str(t)))
    assert q[-1] >= 0 and all(cover[a] >= G*w[a] for a in masks)
    print("verified rational upper bound:", bound,
          "integer threshold:", "INFEASIBLE" if bound < star+1 else "UNRESOLVED")
    print("certificate (decimal mask tuple, multiplier for its orbit average):", cert)
    print("multiplier for summed negative witness inequalities:", q[-1], flush=True)

for n in (10, 11, 12):
    run(n)
```
