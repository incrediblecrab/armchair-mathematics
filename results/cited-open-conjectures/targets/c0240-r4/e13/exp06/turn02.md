```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import gcd

def table(q, a):
    return frozenset((i, j) for i in range(-3, 4) for j in range(-3, 4)
                     if (i + j*a) % q == 0)

def rank(T):
    if len(T) == 1:
        return 0
    return 2 if any(i*v != j*u for (i,j), (u,v) in combinations(T, 2)) else 1

# In rank two, q divides a nonzero determinant of absolute value <= 18.
# In rank one, the table consists of all multiples in the window of its
# shortest relation with j>0. Four distinct rows rule out a=0,1,-1.
possible = {table(q, a) for q in range(4, 19) if gcd(q, 7) == 1
            for a in range(2, q-1)}
possible.add(frozenset({(0, 0)}))
for i, j in product(range(-3, 4), range(1, 4)):
    if j == 1 and abs(i) <= 1:
        continue
    possible.add(frozenset((k*i, k*j) for k in range(-3, 4)
                           if max(abs(k*i), abs(k*j)) <= 3))

reps = {table(11, 4): (11, 4)}
for q in range(4, 88):
    if gcd(q, 7) == 1:
        for a in range(2, q-1):
            reps.setdefault(table(q, a), (q, a))
assert set(reps) == possible

L = [sum(1 << ((v+x) % 7) for x in (0, 1, 3)) for v in range(7)]
def vertical(u):
    return sum(1 << v for v, line in enumerate(L) if not u & ~line)

states = Counter(vertical(u) for u in range(1, 128))
assert sorted(states.values()) == [1]*7 + [4]*7 + [92]
C = {0}
for t in range(7):
    g = sum(1 << ((t-x) % 7) for x in (0, 1, 3))
    C |= {c ^ g for c in C}
assert len(C) == 16 and all(x ^ y in C for x in C for y in C)
assert all(vertical(c) == 0 for c in C if c)
# On ANY four rows, no block contains a nonzero diagonal codeword:
# at most three rows can be full. Two compatible holes therefore cannot
# occupy the same coset of this diagonal code.
wide_upper = 2**28 // len(C)

def solve(q, a):
    F, h = {0, 1, a}, a+1
    H = F | {h}
    orientations = [{(t+x) % q for x in H} for t in range(q)]
    norm = sum((vertical(1) if x == h else 127) << (7*((-x) % q)) for x in H)
    assert norm.bit_count() == 24

    # Generate each occupied row support just once, even if it is in
    # several blocks through the origin. For a nonempty support, every
    # possible horizontal witness is in H-H-H relative to the origin.
    supports = {U for x in H for k in range(1, 5)
                for U in combinations(sorted(orientations[(-x) % q]), k)}
    W = Counter({(1 << (7*q))-1: 1})
    profiles = thin = 1  # empty hole
    for U in sorted(supports):
        T = [t for t, O in enumerate(orientations) if O.issuperset(U)]
        special = [t for t in T if (t+h) % q in U]
        base = sum(127 << (7*t) for t in T if t not in special)
        # Each special orientation reads a DIFFERENT occupied row.
        # All states on the other occupied rows give identical witnesses.
        free = len(U) - len(special)
        for choices in product(states.items(), repeat=len(special)):
            m, w = base, 127**free
            for t, (s, v) in zip(special, choices):
                m |= s << (7*t)
                w *= v
            if m & norm:
                profiles += 15**free
                W[m] += w
                if len(U) <= 3:
                    thin += w
    for k in range(7*q):
        if norm >> k & 1:
            assert sum(w for m, w in W.items() if m >> k & 1) == 2**24

    # Literal witnesses for the seven maximal holes in the proposed tie.
    maximal = [set(product(F, range(7))) | {(h, i)} for i in range(7)]
    blocks = [set(product({(t+x) % q for x in F}, range(7))) |
              {((t+h) % q, j) for j in range(7) if L[v] >> j & 1}
              for t in range(q) for v in range(7)]
    masks = [sum(1 << k for k, b in enumerate(blocks) if X <= b) for X in maximal]
    witnesses = Counter((x & y).bit_count() for x, y in combinations_with_replacement(masks, 2))
    assert witnesses == {3: 7, 1: 21}
    assert not any(all(m >> k & 1 for m in masks) for k in range(7*q))
    lower = 2**21 * (1 + len(maximal))
    assert thin < lower == wide_upper
    return profiles, len(W), sum(W.values()), thin, lower

results = defaultdict(list)
for T, (q, a) in reps.items():
    p, m, w, thin, optimum = solve(q, a)
    results[rank(T)].append((q, a, p, m, w, thin, optimum))
    if (q, a) == (11, 4):
        assert (p, m, w, thin) == (228555, 359, 268421140, 14421648)

for r, rows in sorted(results.items()):
    print("rank", r, "tables", len(rows), "representatives",
          sorted((q,a) for q,a,*_ in rows))
    for label, col in [("profiles",2), ("full masks",3), ("pool weight",4), ("thin pool",5)]:
        vals = [(row[col], row[:2]) for row in rows]
        print(" ", label, "min", min(vals), "max", max(vals))
print("unrestricted optima across all tables:",
      dict(Counter(row[-1] for rows in results.values() for row in rows)))
```
