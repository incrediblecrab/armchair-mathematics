```python
from fractions import Fraction
from itertools import combinations
from math import comb

# Verify the lift from the seven-point computation using trace definitions,
# independently of the ballot-order formulation.
def shattered(F, S):
    return len({a & S for a in F}) == 1 << S.bit_count()

def masks(n, k):
    return [sum(1 << i for i in c) for c in combinations(range(n), k)]

w7 = (105, 90, 70, 42)  # scaled by 105
minimum = [None] * 4
raw_losses = []
for r in range(16):
    R = [u for u in range(4) if (r >> u) & 1]
    # R records which seven-point slices shatter a given probe S.
    # A shattered T of R guarantees S union T is shattered upstairs.
    for k in range(4):
        usable = sum(shattered(R, t) for t in range(4) if k + t.bit_count() <= 4)
        raw = w7[k] * (usable - len(R))
        if raw < 0:
            raw_losses.append((k, r, raw))
        forced = sum(m in R and 0 in R and 3 in R for m in (1, 2)) if k == 3 else 0
        paid = raw + 21 * forced
        assert paid >= 0
        minimum[k] = paid if minimum[k] is None else min(minimum[k], paid)
print("64 support-pattern checks: raw losses (probe size, R mask, scaled loss) =",
      raw_losses, "minimum after middle-slice credit =", minimum)

N = 511
pairs = masks(9, 2)
triples = masks(9, 3)
checks = 0
for W in pairs:
    J = N ^ W
    for S in triples:
        if S & W:
            continue
        for mid in (W & -W, W ^ (W & -W)):
            x = J ^ S
            while True:
                # A top-slice full witness forbids S in the middle.
                top, forbidden = W | S | x, mid | S
                assert (top & forbidden) == forbidden and top != forbidden
                # A bottom-slice empty witness forbids J\S in the middle.
                bottom, forbidden = x, mid | (J ^ S)
                assert (bottom & forbidden) == bottom and bottom != forbidden
                checks += 2
                if x == 0:
                    break
                x = (x - 1) & (J ^ S)
print("strict comparabilities certifying the middle-slice credits =", checks)

w9 = []
for k in range(5):
    coeff = set()
    for P in masks(9, k):
        a = [(P & ~W).bit_count() for W in pairs]
        coeff.add(Fraction(sum(w7[i] for i in a if i < 4), 105 * len(pairs)))
    assert len(coeff) == 1
    w9.append(coeff.pop())
assert w9 == [1, Fraction(8, 9), Fraction(3, 4), Fraction(4, 7), Fraction(1, 3)]
print("exact averaged weights over all 36 splits =", list(map(str, w9)))

B = masks(9, 4)
h = [sum(shattered(B, s) for s in masks(9, i)) for i in range(10)]
D = sum(w9[i] * h[i] for i in range(5)) - len(B)
Q = 252 * len(B) + sum(int(252 * w9[i]) * (comb(9, i) - h[i]) for i in range(1, 5))
print("sharp nine-point layer: size =", len(B), "h =", h, "D =", D, "Q =", Q)
print("normalized branch counts by intersection 0,1,2,3 =", [(a+1)*(5-a) for a in range(4)])
b = [w * comb(9, i) for i, w in enumerate(w9)]
assert [sum(b[:6-j]) for j in range(6)] == [comb(9, 5-j) for j in range(6)]
print("outside-index convolution coefficients =", [int(sum(b[:6-j])) for j in range(6)],
      "sharp (13,5) bound =", comb(13, 5))
```
