```python
try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

# Extend the exact search using certified windows of 256 consecutive powers.
n = 250_000
A = mpz(3) ** n
B = 256
W = B + 64
mask = (1 << (B + W)) - 1
steps = [3**j for j in range(B + 1)]
eligible = near = ultra = 0
hits = [0, 0]
closest = None

for end in (1_000_000, 3_000_000, 5_000_000):
    while n < end:
        length = min(B, end - n)
        v = int((A >> (n - W)) & mask)
        # (3/2)^n = integer*2^B + v/2^W + error, 0 <= error < 2^-W.
        for j in range(1, length + 1):
            s = n + j
            v *= 3
            h = W + j
            u = 1 << h
            # At step j the omitted integer is a multiple of 3, and the
            # propagated error is < (3/2)^B * 2^-W < 2^-64.
            guess = (v + (u >> 1)) >> h
            t = v - (guess << h)
            err = u >> 64
            if t + err < (u >> 1) and abs(t) > (u >> 16) + err:
                eligible += (guess % 3 != 0)
                continue

            # Resolve every possible rounding ambiguity and every possible
            # z <= 2^-16 directly from the full integer power.
            F = A * steps[j]
            Q = mpz(1) << s
            k = (F + (Q >> 1)) >> s
            if k % 3 == 0:
                continue
            eligible += 1
            d = F - (k << s)
            D = abs(d)
            if (D << 16) <= Q:
                near += 1
                if closest is None or D < (closest[1] << (s - closest[0])):
                    closest = (s, D, 1 if d > 0 else -1)

            # k >= (3/2)^s/2 and c < 2*3^s give
            # c^2/P^3 < 4/(27*3^s*z^3). Thus z >= 2^-40 excludes both hits.
            if (D << 40) < Q:
                ultra += 1
                U = F - d
                den = (6 * k * D)**3
                for i, term in enumerate((min(F, U), max(F, U))):
                    if term**2 > den:
                        hits[i] += 1
                        print("HIT: s, convention, sign(d) =", s,
                              ("min", "max")[i], 1 if d > 0 else -1, flush=True)
        A *= steps[length]
        n += length

    print("250001 through", end, "eligible", eligible, "z<=2^-16", near,
          "z<2^-40", ultra, "hits(min,max)", tuple(hits), flush=True)
    if closest is not None:
        s, D, sign = closest
        print("minimum eligible z: s, sign(d), floor(log2 z), floor(2^50 z) =",
              s, sign, D.bit_length() - 1 - s, int((D << 50) >> s), flush=True)
```
