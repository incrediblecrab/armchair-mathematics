```python
from collections import Counter
from math import comb
from shutil import which

# dp[w][(l,b)] counts branch multisets of total order w with l leaves.
# A branch costs 0 if perfectly matchable, 1 if matchable after deleting
# its root, and 2 otherwise. The sum b is capped at 2. The new root
# can be perfectly matched exactly when b=1.
dp = [Counter() for _ in range(26)]
dp[0][0, 0] = 1
rooted_counts = []
for s in range(1, 13):
    types = Counter()
    for (leaves, b), count in dp[s - 1].items():
        cost = (1, 0, 2)[b]
        types[max(1, leaves), cost] += count
    rooted_counts.append(sum(types.values()))
    for (leaves, cost), count in sorted(types.items()):
        multiplicities = [comb(count + k - 1, k) for k in range(25 // s + 1)]
        for w in range(25 - s, -1, -1):
            for (l, b), ways in dp[w].items():
                for k in range(1, (25 - w) // s + 1):
                    dp[w + k*s][l + k*leaves, min(2, b + k*cost)] += ways * multiplicities[k]

survivors = Counter()
rejected = 0
for (leaves, b), count in dp[25].items():
    if b == 1:
        rejected += count
    else:
        survivors[leaves] += count

print("Rooted type counts, sizes 1..12:", rooted_counts)
print("Unique-centroid trees:", sum(dp[25].values()))
print("Rejected for perfect matching:", rejected)
print("Survivors by leaf count:", sorted(survivors.items()))
print("Total survivors:", sum(survivors.values()))
assert rooted_counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
assert (rejected, sum(survivors.values())) == (886_849, 200_950_260)
print("Local C++ compiler available for residue enumeration:",
      any(which(x) is not None for x in ("c++", "g++", "clang++")))
```
