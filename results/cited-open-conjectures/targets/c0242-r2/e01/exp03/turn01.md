```python
from collections import defaultdict
from math import comb, prod
from sympy import prevprime
import sys

sys.set_int_max_str_digits(0)
P = 65537

def certify(n, jumps):
    N = n - 1
    C = [comb(N, b) * prod(abs(b - c) for c in jumps if c != b)
         for b in jumps]
    assert len(set(C)) == 1

    moments = [0] * 5
    value, weight = 0, 1
    for k in range(n + 1):
        if value:
            term = weight
            for j in range(5):
                moments[j] += term
                term *= k
        if k in jumps:
            value ^= 1
        weight = -weight * (n - k) // (k + 1)
    assert moments[:4] == [0] * 4 and moments[4] != 0
    assert (n - 4) * moments[4] == (-1)**(jumps[0] + 1) * n * C[0]
    print("CERTIFICATE n =", n, "jumps =", jumps, "m0..m4 =", moments, flush=True)

def search(n, B, weights):
    s = len(B)
    v = [[(weights[b] * pow(b, j, P)) % P for b in B] for j in range(4)]
    v0, v1, v2, v3 = v
    pairs = defaultdict(list)
    for i in range(s):
        for j in range(i + 1, s):
            key = ((v0[i] + v0[j]) % P) * P + (v1[i] + v1[j]) % P
            pairs[key].append((i, j))

    hits2 = hits3 = hits4 = exact = 0
    for a in range(s - 4):
        for c in range(a + 2, s - 2):
            x0, x1 = v0[a] + v0[c], v1[a] + v1[c]
            for e in range(c + 2, s):
                key = ((x0 + v0[e]) % P) * P + (x1 + v1[e]) % P
                for i, j in pairs.get(key, ()):
                    if not a < i < c < j < e:
                        continue
                    hits2 += 1
                    if (v2[a] + v2[c] + v2[e] - v2[i] - v2[j]) % P:
                        continue
                    hits3 += 1
                    if (v3[a] + v3[c] + v3[e] - v3[i] - v3[j]) % P:
                        continue
                    hits4 += 1
                    jumps = tuple(B[h] for h in (a, i, c, j, e))
                    if all(sum((-1)**h * weights[b] * b**k
                               for h, b in enumerate(jumps)) == 0
                           for k in range(4)):
                        exact += 1
                        certify(n, jumps)
    return (comb(s, 5), hits2, hits3, hits4, exact)

totals = [0] * 5
tested, skipped = [], []
print("t n sites(even,odd) quintuples mod2-moment mod3-moment mod4-moment exact")
for t in range(46, 61):
    n = 4 * t * t
    N = n - 1
    p = int(prevprime(n + 2))
    if n + 1 - p <= 3:
        skipped.append((t, n, p))
        continue
    tested.append(t)
    window = [b for b in range(N + 1) if (2*b - N)**2 <= 16*N]
    weights = {}
    w = comb(N, window[0])
    for b in window:
        weights[b] = w
        w = w * (N - b) // (b + 1)
    assert weights[window[-1]] == comb(N, window[-1])
    classes = [[b for b in window if b % 2 == parity] for parity in (0, 1)]
    row = list(map(sum, zip(*(search(n, B, weights) for B in classes))))
    totals = [x + y for x, y in zip(totals, row)]
    print(t, n, tuple(map(len, classes)), *row, flush=True)
print("tested t:", tested)
print("prime exclusions (t,n,p):", skipped)
print("totals: quintuples, ordered congruence hits at 2/3/4 moments, exact:", *totals)
```
