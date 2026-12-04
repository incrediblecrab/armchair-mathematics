```python
from math import comb, lcm

def bounds(s, low, high):
    # For every c in [low, high], M >= M0 and V <= K*lcm(1,...,2c).
    a0 = low - s
    K = (2*high + 1)*s*(2*high - s + 1)
    M0 = max(4098, 2*a0*a0 + 1, s*(2*low - s + 1)//K.bit_length() + 1)
    return K, M0

pending = []
coarse_count = blocks = 0
for s in range(6, 8192, 2):
    todo = [(s+1, (5*s-2)//2)]
    while todo:
        low, high = todo.pop()
        K, M0 = bounds(s, low, high)
        base = 2*(M0 + low-s + 1)//(s+1)
        if ((base.bit_length()-1)*s >= 4*high + K.bit_length()
                or base**s > K << (4*high)):
            coarse_count += high-low+1
            blocks += 1
        elif low == high:
            pending.append((s, low))
        else:
            mid = (low+high)//2
            todo.extend(((low, mid), (mid+1, high)))

print("Coarse exclusions, certified blocks, remaining, largest remaining span:",
      coarse_count, blocks, len(pending), max(s for s,c in pending))
L = [1]
for c in range(1, max(c for s,c in pending)+1):
    L.append(lcm(L[-1], 2*c-1, 2*c))

misses = []
weakest = None
for s,c in pending:
    K, M0 = bounds(s, c, c)
    lower = comb(M0+c, s)
    upper = K*L[c]
    if lower <= upper:
        misses.append((s,c,M0))
    if weakest is None or lower*weakest[1] < upper*weakest[0]:
        weakest = (lower,upper,s,c,M0)

v,u,s,c,M0 = weakest
print("Exact binomial/lcm exclusions:", len(pending)-len(misses),
      "unresolved:", len(misses), misses[:20])
print("Smallest lower/upper ratio among coarse survivors: floor(log2(ratio)), s,c,M0 =",
      (v//u).bit_length()-1, s, c, M0)
print("Coverage:", coarse_count+len(pending), "pairs (s,c); expected:",
      sum(3*s//2-1 for s in range(6,8192,2)))
```
