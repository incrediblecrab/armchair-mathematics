```python
from collections import Counter

# On S(15,12,2,1), a partition without singletons cannot cut a leaf
# edge. The 2-arm is therefore either attached to the hub or a separate
# block. In each case the remaining tree is a path of connected bundles:
# 12 unit vertices, a hub bundle of weight 4 or 2, then 15 unit vertices.
def spine_types(hub_weight):
    # dp[j][mu] counts cuts of the prefix of weight j with block sizes mu.
    dp = {0: Counter({(): 1})}
    j = 0
    for weight in [1] * 12 + [hub_weight] + [1] * 15:
        j += weight
        counts = Counter()
        for i, prefix in dp.items():
            d = j - i
            if d >= 2:
                for mu, ways in prefix.items():
                    counts[tuple(sorted(mu + (d,)))] += ways
        dp[j] = counts
    return dp[j]

def partitions(n, least=2):
    if n == 0:
        yield ()
    for a in range(least, n + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest

def cut_sum(counts):
    # Theorem 4.1 for k=14: one odd block d>=3, factor -2 per even block.
    total = 0
    for mu, ways in counts.items():
        odd = [d for d in mu if d % 2]
        if len(odd) == 1:
            total += ways * odd[0] * (-2)**(len(mu) - 1)
    return total

attached = spine_types(4)
remainder = spine_types(2)
detached = Counter({(2,) + mu: ways for mu, ways in remainder.items()})
realized = attached + detached
targets = set(partitions(31))
assert set(realized) <= targets

print("Nonsingleton types:", len(targets), "realized:", len(realized),
      "missing:", sorted(targets - set(realized)))
print("Types requiring detachment:", len(set(detached) - set(attached)))
print("Attached cut sum:", cut_sum(attached))
print("Remainder cut sum:", cut_sum(remainder))
print("Detached contribution including the 2-block:", cut_sum(detached))
print("[e_(3,2^14)] X_S =", cut_sum(realized))
```
