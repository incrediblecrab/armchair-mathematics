```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic

def density(lam, mu, seconds=9, state_limit=100000):
    assert all(a > b for a, b in zip(lam, lam[1:]))
    assert all(a > b for a, b in zip(mu, mu[1:]))
    assert len(mu) <= len(lam) and all(0 < a <= b for a, b in zip(mu, lam))
    w, rows = lam[0], len(lam)
    stride = w + 1
    tip = 1 << (w - 1)
    C = sum(1 << (i * stride + i + j)
            for i, length in enumerate(lam)
            for j in range(mu[i] if i < len(mu) else 0, length))
    assert C & tip
    n = C.bit_count()
    row_ones = sum(((1 << w) - 1) << (i * stride) for i in range(rows))
    row_flags = sum(1 << (w + i * stride) for i in range(rows))
    lower_flags = row_flags ^ (1 << w)

    def connected(c):
        occupied = (c + row_ones) & lower_flags
        overlaps = ((c & (c << stride)) + row_ones) & lower_flags
        return occupied == overlaps

    assert connected(C)
    def corners(c):
        return (c & ~(tip | (c << 1) | (c << stride)),
                c & ~(tip | (c >> 1) | (c >> stride)))

    def live(c, mask):
        result = 0
        while mask:
            bit = mask & -mask
            mask ^= bit
            if connected(c ^ bit):
                result |= bit
        return result

    # Pack the ordinary monomial coefficients using balanced radix digits.
    # c_k <= n! binom(n-1,k-1); each refined k-chain contributes at most
    # 3^(k-1) to the monomial coefficient 1-norm. Thus n! 4^(n-1) suffices.
    bits = (factorial(n) << (2 * (n - 1))).bit_length() + 2
    base = 1 << bits
    stop = monotonic() + seconds
    calls = 0

    @cache
    def H(c):
        nonlocal calls
        calls += 1
        if calls % 1024 == 0 and (calls >= state_limit or monotonic() > stop):
            raise TimeoutError
        if c == tip:
            return 1
        sums = []
        for mask in corners(c):
            # If deleting one extremal disconnects, each resulting component
            # contains its neighbor, which no other same-side deletion removes.
            mask = live(c, mask)
            f = 0
            s = mask
            while s:
                d = c ^ s
                if connected(d):
                    h = H(d)
                    f += h if s.bit_count() & 1 else -h
                s = (s - 1) & mask
            sums.append(f)
        lo, hi = sums
        return ((lo - hi) << bits) + hi

    raw = corners(C)
    stats = tuple((m.bit_count(), live(C, m).bit_count()) for m in raw)
    try:
        v = H(C)
        A = []
        for _ in range(n):
            digit = v & (base - 1)
            if digit >= base // 2:
                digit -= base
            A.append(digit)
            v = (v - digit) >> bits
        assert v == 0
        B = [sum(A[j] * comb(n - 1 - j, i - j) for j in range(i + 1))
             for i in range(n)]
        return A, B, stats, calls
    except TimeoutError:
        return None, None, stats, calls
    finally:
        H.cache_clear()

def eval_scaled(A, a, q):
    n = len(A)
    return sum(c * a**i * q**(n - 1 - i) for i, c in enumerate(A))

for lam, mu, expected in [
    ((4, 3, 1), (2,), lambda x: 2*x**2*(1-x)**2),
    ((5, 4, 2, 1), (2,), lambda x: 2*x**3*(1-x)**3*(1+x+2*x*(1-x))),
]:
    A, B, _, _ = density(lam, mu)
    n = len(A)
    for a in range(n + 1):
        q = n + 1
        assert Fraction(eval_scaled(A, a, q), q**(n-1)) == expected(Fraction(a, q))
    print("logged polynomial matched:", lam, mu, "ordinary coefficients:", A)

cases = [
    ((13,11,9,7,5,3,1), (10,8,6,4,2)),
    ((13,11,9,7,5,3,1), (9,7,5,3,1)),
    ((13,12,10,8,6,4,2,1), (10,8,7,5,3,1)),
    ((14,12,10,8,6,4,3,1), (10,9,6,5,3,1)),
    ((15,13,11,9,7,5,3,1), (11,9,7,5,3,1)),
    ((16,14,13,10,8,6,4,2,1), (12,11,8,7,5,3,1)),
    ((17,15,13,11,9,7,5,3,1), (14,12,10,8,6,4,2)),
    ((18,16,14,12,9,7,5,3,1), (15,12,11,7,6,3,2)),
    ((19,17,15,13,11,9,7,5,3,1), (16,14,12,10,8,6,4,2)),
    ((21,19,17,15,13,11,9,7,5,3,1), (18,16,14,12,10,8,6,4,2)),
    ((23,21,19,17,15,13,11,9,7,5,3,1), (20,18,16,14,12,10,8,6,4,2)),
]
for lam, mu in cases:
    A, B, stats, calls = density(lam, mu)
    print("core", lam, mu, "corners (eligible, individually connected):", stats,
          "memo states:", calls, flush=True)
    if A is None:
        print("budget reached; not counted", flush=True)
        continue
    n = len(A)
    grid = [(1,8), (1,4), (1,2), (3,4), (7,8)]
    values = [Fraction(eval_scaled(A, a, q), q**(n - 1)) for a, q in grid]
    first = next((i for i, b in enumerate(B) if b), n)
    last = max((i for i, b in enumerate(B) if b), default=-1)
    slope = sum((Fraction(b, n * comb(n-1, i)) for i, b in enumerate(B)), Fraction())
    print("n", n, "B first index", first, "nontrimmed interior", B[first:last+1],
          "grid", list(map(str, values)), "slope", slope, flush=True)
```
