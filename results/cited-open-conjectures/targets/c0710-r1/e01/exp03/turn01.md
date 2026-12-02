```python
from collections import deque
from math import gcd, isqrt, prod
from sympy import nextprime
import sys

sys.set_int_max_str_digits(0)

def first_run(m):
    p = int(nextprime(m**3 - 1))
    window = deque([p])
    while len(window) < m:
        window.append(int(nextprime(window[-1])))
    skipped = 0
    while m * (window[-1] - window[0]) > window[0]:
        window.append(int(nextprime(window[-1])))
        window.popleft()
        skipped += 1
    return list(window), skipped

def test(h):
    m = 1 << h
    primes, skipped = first_run(m)
    q = prod(primes)
    x = []
    for p in primes:
        u = q // p
        x.append(u * pow(u, -1, p))

    step = 1
    while step < m:
        for start in range(0, m, 2 * step):
            for i in range(start, start + step):
                a, b = x[i], x[i + step]
                x[i], x[i + step] = a + b, a - b
        step *= 2

    for v, t in enumerate(x):
        if h <= 5:
            assert all((t - (-1)**((v & j).bit_count() % 2)) % p == 0
                       for j, p in enumerate(primes))
        r = t % q
        x[v] = min(r, q - r)
    assert x[0] == 1 and len(set(x)) == m

    G = 0
    for r in x:
        G = gcd(G, r*r - 1)
        if G == q:
            break  # Every remaining square is 1 modulo q by CRT.
    assert G > 0 and G % q == 0

    v = max(range(m), key=x.__getitem__)
    S, rem = divmod(x[v]**2 - 1, G)
    assert rem == 0
    b = (3*m*m - 2*m) // 8
    delta = b - S

    # v and G/q specify the exact delta even when it has thousands of digits.
    print(f"h={h} m={m} primes={primes[0]}..{primes[-1]} skipped={skipped}"
          f" vmax={v} G/q={G//q} b={b} sign={(delta>0)-(delta<0)}"
          f" |delta|_bits={abs(delta).bit_length()} floor(1000*S/q)={1000*S//q}",
          flush=True)
    if h <= 5:
        print("  b-S =", delta)
    if h == 2:
        print("  primes =", primes, "roots in row order =", x,
              "G =", G, "indices =", [(r*r-1)//G for r in x])
    if h <= 8 or delta > 0:
        benchmark = sum(1 for z in range(1, isqrt(1 + 24*(b-1)) + 1)
                        if (z*z - 1) % 24 == 0)
        assert benchmark == m - 1
        if h <= 8:
            hits = [n for n in range(b) if isqrt(1 + n*G)**2 == 1 + n*G]
            print(f"  exact Q({b};G,1)={len(hits)}; benchmark={benchmark}",
                  "indices=" + str(hits) if len(hits) <= 10 else "")
        if delta > 0 and b >= 6:
            print("  WITNESS N,q,a =", (b, G, 1),
                  "root,index pairs =", sorted((r, (r*r-1)//G) for r in x))
    return delta > 0 and b >= 6

for h in range(2, 13):
    if test(h):
        break
```
