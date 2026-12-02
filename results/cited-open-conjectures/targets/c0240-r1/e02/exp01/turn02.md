```python
from collections import Counter
from math import comb
from fractions import Fraction

counts = Counter()
max_fraction = Fraction(0)
tight_example = None

def test(n):
    global max_fraction, tight_example
    mask = (1 << n) - 1
    def shift(S, t):
        t %= n
        return ((S << t) & mask) | (S >> (n - t))
    def pts(S):
        return [i for i in range(n) if S >> i & 1]

    # Independent check on labelled sets, with no affine or periodic reduction.
    for U in range(1, mask):
        orbit = [shift(U, t) for t in range(n)]
        for h, V in enumerate(orbit):
            if U == V:
                continue
            A, C, I, K = U & ~V, V & ~U, U & V, U | V
            s = A.bit_count()
            assert s == C.bit_count()
            assert not (A & shift(A, h) or C & shift(C, h))
            counts["ordered (U,h)"] += 1
            by_X, by_D = {}, {}
            for g, T in enumerate(orbit):
                if T == U or T == V or I & ~T or T & ~K:
                    continue
                X, D = T & C, U & ~T
                k = X.bit_count()
                assert 0 < k < s and D.bit_count() == k
                # Both orders of the steps g and h-g stay in the interval.
                W = orbit[(h-g) % n]
                assert not (I & ~W or W & ~K)
                assert shift(C, g) == ((C & ~X) | shift(X, h))
                assert shift(A, g) == ((A & ~D) | shift(D, h))
                by_X.setdefault(X, []).append((g, D))
                by_D.setdefault(D, []).append((g, X))
                counts["intermediate shift triples, with multiplicity"] += 1
            if not by_X:
                continue
            counts["pairs with a forbidden equal-rank cell"] += 1
            for P, groups in ((C, by_X), (A, by_D)):
                stab = {t for t in range(n) if shift(P, t) == P}
                assert s % len(stab) == 0 and 2 * len(stab) <= s
                for fixed, entries in groups.items():
                    g0 = entries[0][0]
                    assert all((g-g0) % n in stab for g, _ in entries)
                    degree = len({v for _, v in entries})
                    m = comb(s, fixed.bit_count())
                    assert degree <= len(entries) <= len(stab) <= m // 2
                    f = Fraction(degree, m)
                    if f > max_fraction:
                        max_fraction = f
                    if f == Fraction(1, 2) and (
                        tight_example is None or s > tight_example["s"]
                    ):
                        tight_example = dict(n=n, B=pts(U), h=h, s=s,
                                             side="X" if P == C else "D",
                                             fixed=pts(fixed), degree=degree,
                                             rank_size=m, shifts=[g for g, _ in entries])

for n in range(2, 14):
    test(n)
print("All identities and bounds verified for every labelled pair through n=13.")
print(dict(counts))
print("Largest forbidden degree / rank size:", max_fraction)
print("Tight example:", tight_example)
```
