```python
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations_with_replacement
from math import comb
from operator import and_

def test(s, alpha):
    q = s + 1
    h = (alpha.numerator * 2**s) // alpha.denominator
    n, d = q*h, h+s
    H = tuple(range(0, n, q))
    D = H + tuple(range(1, q))
    mask = lambda xs: sum(1 << x for x in xs)
    H0, D0, universe = mask(H), mask(D), (1 << n) - 1
    blocks = [((D0 << t) & universe) | (D0 >> (n-t)) for t in range(n)]
    assert len(set(blocks)) == n and D0.bit_count() == d

    overlaps = Counter((D0 & blocks[t]).bit_count() for t in range(1, n))
    for t in range(q, n, q):
        assert D0 & blocks[t] == H0
    cross_max = max((D0 & blocks[t]).bit_count() for t in range(n) if t % q)
    assert cross_max == s+1
    Lnum = sum(m * (2**c-1) for c, m in overlaps.items())
    assert Lnum == (h-1)*(2**h-1) + 3*s*h + 8*(2**s-1-s)
    L = Fraction(Lnum, 2**d)

    # Maximal holes: H and the h singletons in 1+H. Check self-pairs too.
    maxima = [H0] + [1 << (x+1) for x in H]
    witnesses = [mask(t for t, b in enumerate(blocks) if x & b == x)
                 for x in maxima]
    assert all(w & v for w, v in combinations_with_replacement(witnesses, 2))
    assert reduce(and_, witnesses) == 0
    lower = 2**h + h

    # Distinct compatible holes must have distinct column XORs if each
    # translated block has full binary rank. Verify every block, not a sample.
    cols = [(1 << (s + x//q)) | (0 if x % q == 0 else 1 << (x%q-1))
            for x in range(n)]
    for t in range(n):
        pivots = {}
        for x in D:
            v = cols[(x+t) % n]
            while v:
                p = v.bit_length()-1
                if p not in pivots:
                    pivots[p] = v
                    break
                v ^= pivots[p]
        assert len(pivots) == d, (s, h, t)

    # All holes larger than cross_max lie in a single common full coset.
    # Count the small holes outside its cube without counting any hole twice.
    extra = sum(comb(n, i)-comb(h, i) for i in range(cross_max+1))
    upper = 2**h + extra
    assert lower <= min(upper, 2**d)
    side = ">" if 3*Lnum > 2*2**d else "=" if 3*Lnum == 2*2**d else "<"
    print(f"s={s} alpha={alpha} h={h} n={n} ranks={n}/{n} "
          f"L{'='+str(L) if s == 4 else '*10000 floor='+str(10000*Lnum//2**d)} "
          f"({side}2/3) nonprincipal_lower=2^{h}+{h} "
          f"upper_excess_bits={extra.bit_length()} exact_max=2^{d}")
    if s == 4 and alpha == 1:
        print("  overlap histogram:", sorted(overlaps.items()),
              "exact nonprincipal upper:", upper)

for s in (4, 6, 8):
    for alpha in map(Fraction, ("1/2", "2/3", "1", "2")):
        test(s, alpha)
```
