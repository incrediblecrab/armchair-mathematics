```python
from itertools import combinations, pairwise
from functools import lru_cache
from math import comb
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def alternating(t):
    return tuple(t[i // 2] if i % 2 == 0 else t[-1 - i // 2]
                 for i in range(len(t)))

def blue(u, v, n, q):
    d = abs(u - v)
    return min(d, n - d) < q

def count_avoiding(n, q, paths):
    # Independently count 21-site selections. A bit at index m denotes
    # the particular right-half selection with site mask m.
    h = n // 2
    r = n - h
    width = 1 << r
    full = (1 << width) - 1
    by_size = [bytearray(width // 8) for _ in range(r + 1)]
    with_site = [bytearray(width // 8) for _ in range(r)]
    for m in range(width):
        j, k = divmod(m, 8)
        bit = 1 << k
        by_size[m.bit_count()][j] |= bit
        for i in range(r):
            if m & (1 << i):
                with_site[i][j] |= bit
    by_size = [int.from_bytes(b, "little") for b in by_size]
    with_site = [int.from_bytes(b, "little") for b in with_site]

    @lru_cache(maxsize=1024)
    def supersets(m):
        if not m:
            return full
        b = m & -m
        return with_site[b.bit_length() - 1] & supersets(m ^ b)

    bad = [0] * (1 << h)
    for t in paths:
        assert all(blue(u, v, n, q) for u, v in pairwise(alternating(t)))
        mask = sum(1 << x for x in t)
        bad[mask & ((1 << h) - 1)] |= supersets(mask >> h)

    def visit(tab, free, chosen):
        if chosen + free + r < 21 or tab[0] == full:
            return 0
        if free == 0:
            need = 21 - chosen
            return ((by_size[need] & ~tab[0]).bit_count()
                    if 0 <= need <= r else 0)
        half = len(tab) // 2
        lo, hi = tab[:half], tab[half:]
        # Exclude this left site: only lo applies. Include it: both apply.
        exclude = visit(lo, free - 1, chosen)
        include = [a if not b or a == full else b if not a or b == full else a | b
                   for a, b in zip(lo, hi)]
        return exclude + visit(include, free - 1, chosen + 1)

    return visit(bad, h, 0)

for q in (6, 7, 8):
    n = 4 * q - 1
    B = [[blue(u, v, n, q) for v in range(n)] for u in range(n)]
    paths = [(a, b, c, d, e, f, g)
             for a, b, c, d, e, f, g in combinations(range(n), 7)
             if B[a][g] and B[g][b] and B[b][f] and B[f][c]
             and B[c][e] and B[e][d]]
    avoiding = count_avoiding(n, q, paths)
    print(f"q={q} n={n} ambient_blue_AP7={len(paths)}/{comb(n, 7)} "
          f"avoiding_selections={avoiding}/{comb(n, 21)}", flush=True)

    eq = CardEnc.equals(lits=list(range(1, n + 1)), bound=21,
                        encoding=EncType.seqcounter)
    with Solver(name="g3", bootstrap_with=eq.clauses) as solver:
        for t in paths:
            solver.add_clause([-(v + 1) for v in t])
        sat = solver.solve()
        assert sat == (avoiding != 0)
        print("SAT" if sat else "UNSAT", flush=True)
        if sat:
            model = set(solver.get_model())
            sites = [v for v in range(n) if v + 1 in model]
            assert len(sites) == 21
            red4 = sum(all(not blue(u, v, n, q)
                           for u, v in pairwise(t + t[:1]))
                       for t in combinations(sites, 4))
            blue7 = sum(all(blue(u, v, n, q)
                            for u, v in pairwise(alternating(t)))
                        for t in combinations(sites, 7))
            print(f"sites={sites} red_MC4={red4}/{comb(21, 4)} "
                  f"blue_AP7={blue7}/{comb(21, 7)}", flush=True)
            assert red4 == blue7 == 0
```
