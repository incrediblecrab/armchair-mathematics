```python
from itertools import combinations
from math import comb, factorial
from pysat.solvers import Solver

def exchange_obstruction(m):
    # At a rank maximum below m-1 there would be two nonconstant
    # binary vectors u,v with no pair of positions distinguished by both.
    with Solver(name="g4") as s:
        u = list(range(1, m + 1))
        v = list(range(m + 1, 2*m + 1))
        for z in (u, v):
            s.add_clause(z)
            s.add_clause([-i for i in z])
        for i, j in combinations(range(m), 2):
            for a in (0, 1):
                for b in (0, 1):
                    s.add_clause([-z if val else z for z, val in
                                  zip((u[i], u[j], v[i], v[j]),
                                      (a, 1-a, b, 1-b))])
        assert s.solve() is False

    # Independent exhaustive count, grouping labeled (u,v) by their
    # coordinate multiplicities for 00,01,10,11. Exactly ad+bc pairs
    # of positions are distinguished by both vectors.
    tables = ordered = obstructions = 0
    least = None
    F = [factorial(i) for i in range(m + 1)]
    for a in range(m + 1):
        for b in range(m - a + 1):
            for c in range(m - a - b + 1):
                d = m - a - b - c
                if min(a+b, c+d, a+c, b+d) == 0:
                    continue
                choices = F[m] // (F[a]*F[b]*F[c]*F[d])
                improving = a*d + b*c
                tables += 1
                ordered += choices
                if improving == 0:
                    obstructions += choices
                least = improving if least is None else min(least, improving)
    assert ordered == (2**m - 2)**2 and obstructions == 0 and least == 1
    return tables, ordered, obstructions, least

def eliminate(rows):
    piv = {}
    for i, z in enumerate(rows):
        x = 1 << i
        while z:
            p = z.bit_length() - 1
            if p not in piv:
                piv[p] = (z, x)
                break
            a, b = piv[p]
            z, x = z ^ a, x ^ b
    return piv

def balanced_witness(rows):
    m = len(rows)
    full = (1 << m) - 1
    perm = [1 << i for i in range(m)]
    swaps = 0
    while True:
        B = [a ^ b for a, b in zip(rows, perm)]
        piv = eliminate(B)
        r = len(piv)
        if r == m - 1:
            break
        for i, j in combinations(range(m), 2):
            C = B[:]
            d = perm[i] ^ perm[j]
            C[i] ^= d
            C[j] ^= d
            if len(eliminate(C)) == r + 1:
                perm[i], perm[j] = perm[j], perm[i]
                swaps += 1
                break
        else:
            raise AssertionError(("rank ascent failed", m, r))

    # Solve x(A+P)=1; the row space is the even-weight hyperplane.
    z, x = full, 0
    while z:
        a, b = piv[z.bit_length() - 1]
        z, x = z ^ a, x ^ b
    if x & 1:
        x ^= full
    y = xp = 0
    for i, (a, b) in enumerate(zip(rows, perm)):
        if x >> i & 1:
            y ^= a
            xp ^= b
    assert y == full ^ xp and x.bit_count() + y.bit_count() == m
    return swaps, x, y

def exact_counts(m):
    full = (1 << m) - 1
    rows = [1]*(m-1) + [full ^ 1]
    Sw, x, y = balanced_witness(rows)

    images = [0]
    for a in rows:
        images += [z ^ a for z in images]
    balanced = sum(i.bit_count() + z.bit_count() == m for i, z in enumerate(images))

    # Puncture the last output coordinate. In the parity check matrix
    # [A^T | I] this deletes the last row and the last identity column.
    cols = [a & ((1 << (m-1))-1) for a in rows] + [1 << j for j in range(m-1)]
    copies = cols.count(1)
    tail = [a for a in cols if a != 1]
    assert copies == m and len(tail) == m-1
    indexed = [(0, 0)]
    for a in tail:
        indexed += [(j+1, z ^ a) for j, z in indexed]
    N = sum(comb(copies, m-j) for j, z in indexed if z == ((m-j) & 1))
    assert balanced == 2*N == 2
    return (Sw, x, y), balanced, N

for m in (6, 10, 12, 14, 18):
    sig = exchange_obstruction(m)
    witness, balanced, N = exact_counts(m)
    identity_swaps, _, _ = balanced_witness([1 << i for i in range(m)])
    print("M", m, "(tables,labeled,obstructions,min_exchanges)", sig,
          "identity swaps", identity_swaps, "singular (swaps,x,xA)", witness,
          "extended balanced words", balanced, "punctured indexed N_M", N, flush=True)
```
