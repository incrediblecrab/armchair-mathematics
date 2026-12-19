```python
from itertools import product
from math import comb
from collections import Counter

# Any three labels in C32 + C16 can be ordered so that labels 0 and 1
# have the same long-coordinate parity. The canonical labels attaining
# exactly the margins below are (0,0), (0,1), (1,0), in that order.
labels = ((0, 0), (0, 1), (1, 0))
T, L = 96, 188
margins = [(a, b, T-a-b) for a in range(T+1) for b in range(T-a+1)
           if all(sum(x*v[k] for x, v in zip((a,b,T-a-b), labels)) % n == 0
                  for k, n in enumerate((32,16)))]
pairs = list(product(margins, repeat=2))
assert all(all(x % 16 == 0 for x in r) and r[2] % 32 == 0 for r in margins)

cuts, masks = [], []
for I, J in product(range(1,8), repeat=2):
    C = sum(1 << (3*i+j) for i,j in product(range(3),repeat=2)
            if I >> i & 1 and J >> j & 1)
    cuts.append(C)
    demand = [sum(r[i] for i in range(3) if I >> i & 1)
              + sum(c[j] for j in range(3) if J >> j & 1) - T for r,c in pairs]
    masks.append([sum(1 << p for p,d in enumerate(demand) if d <= s)
                  for s in range(200)])

# A 32-sum implies a 96-sum: after removing it, examine 124 terms.
# D(G + C32)=124 gives a zero sum of length 32, 64, or 96.
# Only the first case needs another step; exactly 124 terms can then
# be examined again, and all three outcomes now give 96.
# Hence a candidate has each entry <=31. Two entries >=16 in the
# same parity class also give a 32-sum by taking 16 of each.
classes = [[3*i+j for i,j in product(range(3),repeat=2)
            if (int(i==2),int(j==2)) == color]
           for color in product(range(2),repeat=2)]
# Three heavy cells give total at most 3*31+6*15=183.
# Thus exactly one cell in each class is heavy, and its capacity
# vector is the upper corner U minus a nonnegative deficit totaling 11.
seen = Counter()
covered = Counter()
first_survivor = None
for H in product(*classes):
    U = [15 + 16*(i in H) for i in range(9)]
    deficit = sum(U)-L
    assert deficit == 11
    order = list(H) + [i for i in range(9) if i not in H]
    remaining = [sum(1 << i for i in order[j:]) for j in range(10)]
    sums = [sum(U[i] for i in range(9) if C >> i & 1) for C in cuts]
    current = U.copy()
    def visit(j, d, sums):
        global first_survivor
        seen[j] += 1
        possible = (1 << len(pairs))-1
        for C,s,table in zip(cuts,sums,masks):
            # Put all outstanding deficit inside this cut if it intersects
            # any unassigned cell. This gives its exact minimum capacity.
            low = s - (d if C & remaining[j] else 0)
            possible &= table[low]
            if not possible:
                break
        if possible:
            n = 9-j
            covered[j] += comb(d+n-1,n-1) if n else 1
            return
        if j == 9:
            assert d == 0 and sum(current) == L
            covered["surviving"] += 1
            if first_survivor is None:
                first_survivor = tuple(current)
            return
        i = order[j]
        for x in (range(d+1) if j < 8 else (d,)):
            current[i] = U[i]-x
            visit(j+1, d-x, [s-x*((C>>i)&1) for C,s in zip(cuts,sums)])
        current[i] = U[i]
    visit(0,deficit,sums)

total = len(list(product(*classes))) * comb(19,8)
assert sum(covered.values()) == total
print("labels:", labels, "margins:", margins, "margin pairs:", len(pairs))
print("heavy patterns:", len(list(product(*classes))), "residual capacities:", total)
print("nodes by depth:", dict(seen), "capacities certified by depth:", dict(covered))
print("unresolved:", covered["surviving"], "first:", first_survivor)
```
