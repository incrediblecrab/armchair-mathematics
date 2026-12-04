```python
from collections import Counter
from itertools import combinations
from math import gcd, comb
from shutil import which
from importlib.util import find_spec

print("Arithmetic backends:", {s: which(s) for s in ("sage", "magma", "gp", "mwrank", "Magma")})
print("Python backends:", {s: find_spec(s) is not None for s in ("sage", "cypari2", "flint", "galois")})

# Translation, reflection and dilation over Q preserve the sextic curve:
# if h=c+d*k, substitute T=d*U-c and Y=d**3*V.
aff = {}
for rest in combinations(range(1, 29), 5):
    H = (0,) + rest
    d = gcd(*rest)
    K = tuple(h // d for h in H)
    aff[H] = min(K, tuple(K[-1] - k for k in reversed(K)))

raw, pooled = Counter(), Counter()
n = 0
for rest in combinations(range(1, 29), 6):
    P = (0,) + rest
    subs = set()
    for j in range(7):
        S = P[:j] + P[j+1:]
        subs.add(tuple(h - S[0] for h in S))
    raw.update(subs)
    pooled.update({aff[S] for S in subs})
    n += 1
assert n == comb(28, 6) == 376740 and len(raw) == len(aff)
print("Seven-hit patterns, translated sextuples, affine classes:", n, len(raw), len(pooled))
print("Top translated sextuples by distinct patterns:", raw.most_common(8))
print("Top affine classes by distinct patterns:", pooled.most_common(30))
print("Affine coverage histogram (coverage, number of classes):", sorted(Counter(pooled.values()).items(), reverse=True)[:30])
```
