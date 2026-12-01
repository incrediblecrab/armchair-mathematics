```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate
from math import ceil, comb, floor
import numpy as np
import sympy as sp

D = 20
N = 1 << 15

# Bit v-1 denotes the nonzero four-bit vector with integer value v.
def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()
        mask ^= bit

span = [0] * N
for m in range(1, N):
    bit = m & -m
    v = bit.bit_length()
    h = span[m ^ bit]
    span[m] = h if h & bit else h | bit | sum(1 << ((v ^ w) - 1) for w in points(h))
spaces = sorted(set(span))
assert len(spaces) == 67

# Adjacent coordinate swaps and one transvection generate GL(4,2).
generators = []
for k in range(4):
    image = [0] * 16
    for v in range(1, 16):
        if k == 3:
            w = v ^ ((v & 1) << 1)
        else:
            c = ((v >> k) ^ (v >> (k + 1))) & 1
            w = v ^ ((3 * c) << k)
        image[v] = 1 << (w - 1)
    g = [0] * N
    for m in range(1, N):
        bit = m & -m
        g[m] = g[m ^ bit] | image[bit.bit_length()]
    generators.append(g)

canon = [-1] * N
reps = []
for m in range(N):
    if canon[m] >= 0:
        continue
    reps.append(m)
    canon[m] = m
    todo = [m]
    while todo:
        h = todo.pop()
        for g in generators:
            w = g[h]
            if canon[w] < 0:
                canon[w] = m
                todo.append(w)

rank = {s: span[s].bit_count().bit_length() for s in reps}
reps.sort(key=lambda s: (rank[s], s))
full = [s for s in reps if rank[s] == 4]
labeled = sum(span[m] == N - 1 for m in range(N))
assert labeled == 31232
print("Spanning labeled supports:", labeled, "orbits:", len(full),
      "orbits by support size:", sorted(Counter(s.bit_count() for s in full).items()),
      flush=True)

# For each projected support count admissible T by the orbit of S intersect T.
lower = {}
for s in reps:
    lower[s] = Counter(canon[s & T] for T in spaces if span[s & T] == T)
    assert lower[s][s] == 1

gauss = [[1]]
for b in range(1, D + 1):
    prev = gauss[-1]
    gauss.append([1] + [prev[a-1] + (prev[a] << a) for a in range(1, b)] + [1])

L = (D + 4) // 2 + 1
data = [dict() for _ in range(D + 1)]
for adjoin in (False, True):
    flag_sum = {(0, 0): [1] + [0] * (L - 1)}
    invK = {(0, 0): (1,)}
    for b in range(D + 1):
        for s in reps:
            r = b + rank[s]
            if r == 0 or (s == 0 and not adjoin):
                continue
            by_rank = [[0] * L for _ in range(r)]
            diff = [0] * (r + 2)
            shifted = [0] * (r + 1)
            for z, number_T in lower[s].items():
                t = rank[z]
                for a in range(1 if z == 0 and not adjoin else b + 1):
                    i = a + t
                    if i == r:
                        assert (a, z) == (b, s)
                        continue
                    e = r - i
                    count = (number_T * gauss[b][a]) << ((b - a) * t)
                    row = by_rank[i]
                    for j, v in enumerate(flag_sum[a, z]):
                        if v:
                            row[j] += count * v

                    # Independent incidence calculation: F K = delta, H* = F V.
                    signed = -count if e % 2 else count
                    for j, v in enumerate(invK[a, z]):
                        w = signed * v
                        diff[j] -= w
                        diff[j + e + 1] += w
                        shifted[j + e] += w

            # Complementary flag-h sum. In states (last not a, last a),
            # a sends (u,v) to (0,t*u); b sends it to (u+v,0).
            # A missing chain rank contributes a-b, a present rank contributes b.
            # Only the first terminal state is accepted: the last rank cannot be a.
            u, v = [0] * L, [0] * L
            for row in by_rank:
                assert u[-1] == 0
                u, v = [c - p - q for c, p, q in zip(row, u, v)], [0] + u[:-1]
            flag_sum[b, s] = [p + q for p, q in zip(u, v)]
            assert not any(u[(r - 1) // 2 + 1:])
            gamma = tuple(u[:(r - 1) // 2 + 1])
            fp = tuple(accumulate(diff[:-1]))
            invK[b, s] = fp
            hp = [p + q for p, q in zip(fp, shifted)]
            expanded = [0] * (r + 1)
            for j, c in enumerate(gamma):
                n = r - 1 - 2*j
                for h in range(n + 1):
                    expanded[j + h] += c * comb(n, h)
            assert expanded == hp, (adjoin, b, s, gamma, hp)
            if rank[s] == 4:
                data[b][adjoin, s] = gamma
    print("Both exact recursions agree for kernel-column choice", adjoin, flush=True)

def root_guesses(g):
    if g[-1] <= 0 or g[0] <= 0:
        return None
    roots = np.roots([c / max(g) for c in reversed(g)])
    if any(z.imag != 0 or z.real >= 0 for z in roots):
        return None
    return sorted(float(z.real) for z in roots)

def between(lo, hi):
    if not lo < hi:
        return None
    for den in range(1, 1001):
        num = ceil(hi * den) - 1
        if num > lo * den:
            return Fraction(num, den)
    return Fraction((lo + hi) / 2)

def nodes_for(rows):
    if not rows or any(row is None for row in rows):
        return None
    k = len(rows[0])
    return [between(max(row[i-1] for row in rows), min(row[i] for row in rows))
            for i in range(1, k)]

def certifies(g, nodes):
    k = len(g) - 1
    if (nodes is None or len(nodes) != k - 1 or any(q is None for q in nodes)
        or nodes != sorted(set(nodes)) or any(q >= 0 for q in nodes)
        or g[0] <= 0 or g[-1] <= 0):
        return False
    for i, q in enumerate(nodes, 1):
        a, b = q.numerator, q.denominator
        value, power = g[-1], 1
        for c in reversed(g[:-1]):
            power *= b
            value = value * a + c * power
        if (-1)**(k-i) * value <= 0:
            return False
    return True

x = sp.Symbol("t")
simple = repeated = failures = 0
for d, cases in enumerate(data):
    assert len(cases) == 2 * len(full)
    polys = set(cases.values())
    guesses = {g: root_guesses(g) for g in polys}
    common = nodes_for(list(guesses.values()))
    shared = all(certifies(g, common) for g in polys)
    count = Counter()
    for (adjoin, s), g in cases.items():
        if shared or certifies(g, nodes_for([guesses[g]])):
            simple += 1
            count["simple-negative"] += 1
            continue
        p = sp.Poly.from_list(list(reversed(g)), x, domain=sp.ZZ)
        sf = p.sqf_part()
        neg = int(sf.count_roots(-sp.oo, 0)) - int(sf.eval(0) == 0)
        real = int(sf.count_roots(-sp.oo, sp.oo))
        if neg == sf.degree() and p.degree() == len(g)-1 == sf.degree():
            simple += 1
            count["simple-negative"] += 1
        elif neg == sf.degree():
            repeated += 1
            count["negative-with-multiplicity-or-degree-drop"] += 1
        else:
            failures += 1
            count["exceptions"] += 1
            print("EXCEPTION: S =", [format(v, "04b") for v in points(s)],
                  "d =", d, "adjoin =", adjoin, "Gamma ascending =", g,
                  "degree, square-free degree, negative and real Sturm counts =",
                  (p.degree(), sf.degree(), neg, real), flush=True)
    print("d =", d, "distinct Gamma =", len(polys), "results =", dict(count),
          "common interior separators =", [str(q) for q in common] if shared else None,
          flush=True)

s = canon[sum(1 << (v-1) for v in (1, 2, 3, 4, 8, 12, 15))]
print("Example support:", [format(v, "04b") for v in points(s)], "d = 5")
for adjoin in (False, True):
    print("adjoin =", adjoin, "Gamma ascending =", data[5][adjoin, s])
print("Totals: simple-negative, repeated/degree-drop, exceptions =", simple, repeated, failures)
```
