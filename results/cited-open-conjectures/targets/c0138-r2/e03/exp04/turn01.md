```python
from math import gcd

LIMIT = 250_000
ends = [3, 9, 99, 999, 9_999, 99_999, LIMIT]

def floor_log2_ratio(n, d):
    e = n.bit_length() - d.bit_length()
    if (n < (d << e)) if e >= 0 else ((n << -e) < d):
        e -= 1
    return e

A = 3
lo = 2
for hi in ends:
    eligible = 0
    hits = [0, 0]
    best = [None, None]
    nearest = None

    for s in range(lo, hi + 1):
        A *= 3
        B = 1 << s
        r = A & (B - 1)
        round_up = r.bit_length() == s  # r is odd, so there is no tie
        d = r - B if round_up else r
        k = (A >> s) + round_up
        if k % 3 == 0:
            continue
        eligible += 1
        D = abs(d)

        # Compare z = D/2^s exactly; only shift on equal binary exponents.
        e = D.bit_length() - 1 - s
        if (nearest is None or e < nearest[0] or
            (e == nearest[0] and D < (nearest[1] << (s - nearest[2])))):
            nearest = (e, D, s, 1 if d > 0 else -1)

        # P = 6kD >= 2^(bits(k)+bits(D)); c < 2A.
        # Thus BOTH squared-term ratios are strictly below 2^upper.
        upper = 2 * (A.bit_length() + 1) - 3 * (k.bit_length() + D.bit_length())
        if best[0] is not None and upper <= min(0, best[0][3], best[1][3]):
            continue

        U = A - d
        P = 6 * k * D
        den = P**3
        for i, term in enumerate((min(A, U), max(A, U))):
            num = term**2
            if num > den:
                hits[i] += 1
                print("HIT: convention, s, sign(d) =", ("min", "max")[i], s, 1 if d > 0 else -1)
            old = best[i]
            if old is None or num * old[2] > old[1] * den:
                best[i] = (s, num, den, floor_log2_ratio(num, den))

    print(f"s={lo}..{hi}: eligible={eligible}, hits(min,max)={tuple(hits)}")
    for label, (s, n, h, e) in zip(("min", "max"), best):
        detail = ""
        if s <= 100:
            g = gcd(n, h)
            detail = f", exact ratio={n//g}/{h//g}"
        print(f"  largest {label}^2/P^3: s={s}, floor(log2 ratio)={e}{detail}")
    e, D, s, sign = nearest
    print(f"  smallest eligible z: s={s}, sign(d)={sign}, floor(log2 z)={e}")
    lo = hi + 1
```
