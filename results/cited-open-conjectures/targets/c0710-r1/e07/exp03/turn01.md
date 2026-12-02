```python
from math import gcd, isqrt
from collections import Counter
from importlib.util import find_spec
from shutil import which

P = (2, 3, 5, 7, 11, 13)
T = 10**18
groups = [[] for _ in range(64)]
mask_of = {}

def generate(k, n, mask):
    if k == len(P):
        groups[mask].append(n)
        mask_of[n] = mask
        return
    generate(k + 1, n, mask)
    while n <= T // P[k]:
        n *= P[k]
        generate(k + 1, n, mask | (1 << k))

generate(0, 1, 0)
solutions = {(1, 1, 2)}
order = sorted(range(64), key=lambda m: (m.bit_count(), m))
for h, m in enumerate(order):
    for n in order[h+1:]:
        if (m & n) or (63 ^ (m | n)).bit_count() < n.bit_count():
            continue
        for x in groups[m]:
            for y in groups[n]:
                for z in (x+y, abs(x-y)):
                    k = mask_of.get(z)
                    if k is None or k & (m | n):
                        continue
                    a, b, c = sorted((x, y, z))
                    assert a+b == c and gcd(a, b) == 1
                    solutions.add((a, b, c))

print("bounded S-unit enumeration: w <=", T, "smooth integers", len(mask_of),
      "unordered primitive triples", len(solutions),
      "largest by w", max(solutions, key=lambda t: t[2]))
print("available exact-arithmetic backends",
      {m: find_spec(m) is not None for m in ("flint", "fpylll", "cypari2", "gmpy2", "sage")},
      {m: which(m) for m in ("gp", "sage", "fplll")})

def scan(N, target, klim):
    bench = [j for j in range(N) if isqrt(1+24*j)**2 == 1+24*j]
    assert len(bench)+1 == target
    hist = Counter()
    best = None
    windows = 0
    for v1, v2, w in sorted(solutions):
        for u in sorted({v1, v2}):
            for K in range(2, klim+1):
                for i in range(1, K):
                    p, d = i*w*w-K*u*u, 2*(K*u-i*w)
                    if p*d <= 0:
                        continue
                    if d < 0:
                        p, d = -p, -d
                    g = gcd(p, d)
                    p, d = p//g, d//g
                    # Multiply by (i*d)^2, so integer-square tests are exact.
                    A, B = (i*p)**2, i*d*u*(2*p+u*d)
                    assert A+i*B == (i*(p+u*d))**2
                    assert A+K*B == (i*(p+w*d))**2
                    lo = K-N+1
                    terms = [A+j*B for j in range(lo, N)]
                    hits = [t >= 0 and isqrt(t)**2 == t for t in terms]
                    count = sum(hits[:N])
                    maximum = count
                    for start in range(lo, 1):
                        if start != lo:
                            h = start-lo
                            count += hits[h+N-1] - hits[h-1]
                        maximum = max(maximum, count)
                        if best is None or count > best[0]:
                            best = (count, A+start*B, B, u, w, i, K, start,
                                    [j for j in range(N) if hits[start-lo+j]])
                    hist[maximum] += 1
                    windows += 1-lo
    print("N", N, "benchmark", bench, "target", target, "windows", windows,
          "triple-parameter maximum histogram", sorted(hist.items()),
          "best (count,a,q,u,w,i,K,start,indices)", best)

scan(57, 13, 9)
scan(70, 14, 11)
```
