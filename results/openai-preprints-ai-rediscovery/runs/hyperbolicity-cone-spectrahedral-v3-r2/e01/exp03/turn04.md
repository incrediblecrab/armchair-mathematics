```python
from itertools import combinations
from collections import Counter

E = set(range(8))
A,B,C,D = [frozenset((2*i,2*i+1)) for i in range(4)]
bad = {A|B,A|C,A|D,B|C,B|D}
bases = {frozenset(b) for b in combinations(E,4)} - bad
def rank(s):
    return max(len(b & s) for b in bases)
nonspanning = [frozenset(s) for k in range(9) for s in combinations(E,k)
               if rank(set(s)) < 4]

# For a quadratic multiplier, the zero elements together with a single
# parallel class of rank-one elements form a nonspanning set F: h(1_F)=0
# whereas 1_B is interior for every basis B. For j in this class and i!=j,
# the possible rank-two partners k of j, other than i, are exactly E\(F+{i}).
# To identify W_i intersect (W_j+W_k) for different partners, connect
# k,l if {i,j,k,l} is a V-basis. Test all possible exceptional sets F.
stats = Counter()
for f in nonspanning:
    for j in f:
        for i in E-{j}:
            partners = E-f-{i}
            missing = [(k,l) for k,l in combinations(partners,2)
                       if frozenset((i,j,k,l)) not in bases]
            assert len({v for edge in missing for v in edge}) == 2*len(missing)
            assert len(partners) >= 3
            start = next(iter(partners))
            reached = {start}
            for _ in range(2):
                reached |= {l for k in reached for l in partners-{k}
                            if frozenset((i,j,k,l)) in bases}
            assert reached == partners
            stats[len(partners), len(missing)] += 1
print("nonspanning counts by size:", sorted(Counter(map(len,nonspanning)).items()))
print("partner-star checks:", sum(stats.values()))
print("(partner count, deleted matching size):", sorted(stats.items()))
```
