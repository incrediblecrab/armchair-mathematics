```python
from math import isqrt, prod
from time import monotonic
from sympy import primerange

# Exclude all endpoint masks at a rank simultaneously. At an auxiliary
# prime p, retain every possible value of a mod p for which BOTH
# endpoints are squares. A real hit set must survive one mask per prime.
primes = list(map(int, primerange(2, 2000)))
deadline = monotonic() + 255

def sieve(m):
    h = m // 2
    N = h * (3*h + (1 if m % 2 else -1)) // 2
    s = N - 1
    q = 8 * prod(primes[1:m])
    assert sum(isqrt(1+24*i)**2 == 1+24*i for i in range(N)) == m-1
    interior = (1 << s) - 2
    target = m - 2
    stages = []
    for p in primes[m:m+18]:
        qr = {j*j % p for j in range(p)}
        masks = set()
        for a in qr:
            if (a+q*s) % p in qr:
                period = sum(1 << i for i in range(p) if (a+q*i) % p in qr)
                mask = 0
                for shift in range(0, s, p):
                    mask |= period << shift
                masks.add(mask & interior)
        stages.append((p, tuple(masks)))
    stages.sort(key=lambda t: (len(t[1]), sum(v.bit_count() for v in t[1])))
    alive = [0] * (len(stages)+1)
    ticks = 0

    def visit(depth, possible):
        nonlocal ticks
        alive[depth] += 1
        if depth == len(stages):
            return True
        ticks += 1
        if not (ticks & 8191) and monotonic() >= deadline:
            raise TimeoutError
        for mask in stages[depth][1]:
            z = possible & mask
            if z.bit_count() >= target and visit(depth+1, z):
                return True
        return False

    passed = visit(0, interior)
    depth = max(j for j, n in enumerate(alive) if n)
    print("m", m, "N", N, "result", "inconclusive" if passed else f"C <= {m-1}",
          "aux primes", [p for p, _ in stages[:depth+1]],
          "surviving tuple counts", alive[:depth+2], flush=True)

for m in range(24, 79):
    try:
        sieve(m)
    except TimeoutError:
        print("Time limit; no conclusion for m =", m, flush=True)
        break
```
