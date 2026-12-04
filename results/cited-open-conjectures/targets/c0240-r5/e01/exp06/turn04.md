```python
from collections import Counter
from itertools import combinations
from fractions import Fraction

for D, e in [({0, 1, 3}, 2), ({2, 4, 5}, 6), ({0, 1, 2, 4}, 3)]:
    d = len(D)
    F = [{(a+s) % 7 for a in D} for s in range(7)]
    h = [(e+s) % 7 for s in range(7)]

    # R_s is the set of actual omissions fitting some translate of residue s.
    # |R_i intersect R_j| = x^u y^v with x=2^m, y=m+1.
    def pair_type(i, j):
        return len(F[i] & F[j]), int(h[i] in F[j]) + int(h[j] in F[i])

    pairs = Counter(pair_type(i, j) for i, j in combinations(range(7), 2))
    assert all(u == d-2 for u, v in pairs)
    print("D,e", sorted(D), e, "pair types (u,v): multiplicity", sorted(pairs.items()))

    # All-ambiguous families lie in the union of the 21 pair intersections.
    # Normalized by x^d, each term y^v/x^2 is decreasing for m>=4 (v<=2).
    # If all members admit shift residue 0 and none forces a single actual
    # translate, all are either inside F[0] or in R_0 intersect some other R_s.
    amb4 = Fraction(sum(n * 5**v for (u, v), n in pairs.items()), 16**2)
    extra4 = Fraction(sum(5**pair_type(0, j)[1] for j in range(1, 7)), 16**2)
    assert amb4 < 1 and extra4 < 1
    print("m>=4 upper bounds / x^d: ambiguous <=", amb4,
          "common residue <=", 1+extra4, "canonical = 2")

    # At m=3 enumerate the actual submasks of all 21 translates, not
    # compressed profiles. Record *actual* translates to identify forcing.
    A = {a for a in range(21) if a % 7 in D} | {e}
    translates = [sum(1 << ((a+j) % 21) for a in A) for j in range(21)]
    fits = {}
    for j, T in enumerate(translates):
        H = T
        while True:
            fits[H] = fits.get(H, 0) | (1 << j)
            if not H:
                break
            H = (H-1) & T
    fibres = [sum(1 << a for a in range(i, 21, 7)) for i in range(7)]
    triples = [sum(1 << ((s+i) % 7) for i in range(3)) for s in range(7)]
    amb = common = 0
    triple_counts = Counter()
    for H, J in fits.items():
        if J.bit_count() == 1:
            continue
        residues = (J | (J >> 7) | (J >> 14)) & 127
        common += bool(residues & 1)
        if residues.bit_count() >= 2:
            amb += 1
            support = sum(1 << i for i, f in enumerate(fibres) if H & f)
            triple_counts[support] += 1

    amb_upper = amb
    if d == 4:
        # Disjoint support triples use six fibres, but each translate has
        # only five. Thus all represented triple supports pairwise intersect.
        alpha = max(len(C) for k in range(8) for C in combinations(triples, k)
                    if all(i & j for i, j in combinations(C, 2)))
        assert len({triple_counts[T] for T in triples}) == 1
        lost = (7-alpha) * triple_counts[triples[0]]
        amb_upper -= lost
        print("ambiguous omissions per consecutive triple", triple_counts[triples[0]],
              "max represented triples", alpha, "excluded omissions >=", lost)
    canonical = 1 << (3*d+1)
    assert max(amb_upper, common) < canonical
    print("m=3 ambiguous pool", amb, "compatible family upper", amb_upper,
          "common residue upper", common, "canonical", canonical)
```
