```python
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
from sympy.utilities.iterables import partitions

def direct_check_m4():
    blocks = [sum(1 << i for i in c) for c in combinations(range(12), 4)]
    full = (1 << 12) - 1
    triples = [(a, b, full ^ a ^ b) for a, b in combinations(blocks, 2)
               if not (a & b) and a < b < (full ^ a ^ b)]
    # Sort numerically: combinations(blocks, 2) need not produce a < b.
    blocks.sort()
    triples = [(a, b, full ^ a ^ b) for a, b in combinations(blocks, 2)
               if not (a & b) and b < (full ^ a ^ b)]
    assert len(triples) == 5775
    def fixes(lengths):
        perm = []
        for j in lengths:
            start = len(perm)
            perm.extend(range(start + 1, start + j))
            perm.append(start)
        image = {a: sum(1 << perm[i] for i in range(12) if a & (1 << i))
                 for a in blocks}
        return any(image[a] in t and image[b] in t and image[c] in t
                   for t in triples for a, b, c in (t,))
    return fixes

direct = direct_check_m4()
results = []
for m in range(4, 20):
    n = 3*m
    fact = factorial(n)
    order = fact // 2
    factors = {j: [j**a * factorial(a) for a in range(n//j + 1)]
               for j in range(1, n + 1)}
    stride = 2*m + 1
    grid = sum(((1 << (m+1)) - 1) << (stride*i) for i in range(m+1))
    goal = 1 << (stride*m + m)
    mass = [0]*8
    types = [0]*8
    for p in partitions(n):
        if (n - sum(p.values())) % 2:
            continue
        size = fact // prod(factors[j][a] for j, a in p.items())
        rotate = all(j % 3 == 0 for j in p)
        lengths = [j for j, a in p.items() for _ in range(a)]

        # For a block transposition, every odd cycle must be in the fixed block.
        need = m - sum(j for j in lengths if j % 2)
        swap = False
        if need >= 0:
            sums = 1
            for j in lengths:
                if j % 2 == 0 and j <= need:
                    sums |= sums << j
            swap = bool(sums & (1 << need))

        # Bit (stride*a + b) means two disjoint cycle selections sum to a,b.
        keep = False
        if max(p) <= m:
            pairs = 1
            for j in lengths:
                pairs = (pairs | (pairs << j) | (pairs << (stride*j))) & grid
            keep = bool(pairs & goal)

        mask = int(keep) + 2*int(swap) + 4*int(rotate)
        if m == 4:
            assert bool(mask) == direct(lengths), lengths
        mass[mask] += size
        types[mask] += 1

    assert sum(mass) == order
    a = prod(Fraction(3*i+1, 3*i+3) for i in range(m))
    b = prod(Fraction(1-3*i, 3*i+3) for i in range(m))
    assert Fraction(sum(mass[4:]), order) == a+b
    D = mass[0]
    delta = Fraction(D, order)
    results.append((delta, m, D, order))
    print(f"m={m:2d}  missed/even types={types[0]}/{sum(types)}  "
          f"delta={delta} ({float(delta):.7f})  325D-89|G|={325*D-89*order}",
          flush=True)
    if m == 4:
        print("m=4 masses by mask 0..7 (bits: keep, swap, rotate):", mass)

delta, m, D, order = min(results)
print("minimum: m, D, |G|, delta, gap above target:",
      m, D, order, delta, delta-Fraction(89,325))
print("counterexamples:", [m for d,m,D,N in results if 325*D < 89*N])

# Both absolute binomial coefficients decrease from m=20 onward.
a20 = prod(Fraction(3*i+1, 3*i+3) for i in range(20))
b20 = prod(Fraction(1-3*i, 3*i+3) for i in range(20))
print("rotation upper bound for all m>=20:", a20+abs(b20),
      "< 1/17:", a20+abs(b20) < Fraction(1,17))
```
