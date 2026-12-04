```python
from collections import Counter
from itertools import combinations, product
from math import comb
import numpy as np

def labels(text):
    return np.array([[0]*5] + np.eye(5, dtype=int).tolist() +
                    [[-int(s[i]) % 8 for i in range(1, 6)] for s in text.split()])

cases = [
    (13, labels("710070 701070 700170 700071"), (5, 9)),
    (21, labels("071007 070107 170007 070017"), (8, 9)),
]

def layers(P, cap):
    dp = np.zeros((41,) + (8,)*5, dtype=bool)
    dp[(0,)*6] = True
    for p, c in zip(P, cap):
        for _ in range(c):
            dp[1:] |= np.roll(dp[:-1], tuple(map(int, p)), axis=(1,2,3,4,5))
    return dp

def boxes(total):
    for la in range(total+1):
        for lb in range(total-la+1):
            for ix in combinations(range(10), total-la-lb):
                yield tuple(int(i in ix) for i in range(10)) + (la, lb)

def remainder_ways(n, d):
    # Number of n-tuples in [0,7]^n summing to d.
    if d < 0: return 0
    return sum((-1)**i * comb(n, i) * comb(d-8*i+n-1, n-1)
               for i in range(min(n,d//8)+1))

assert len(list(boxes(3))) == 244
recovered = Counter()
for cid, P, med in cases:
    full = layers(P, [7]*10)
    z = (0,)*5
    assert not full[(8,)+z] and not full[(40,)+z]
    assert full[39].all()
    # Check every possible carry after a 4+4 packet for both marked media.
    safe = {}
    for low in range(10):
        cap = [7-(i==low) for i in range(10)]
        L = layers(P, cap)[39]
        holes = np.argwhere(~L)
        assert holes.shape == (1,5) and np.array_equal(holes[0], -P[low] % 8)
        safe[low] = [j for j in med if all(
            L[tuple((-P[j]+4*np.array(t))%8)] for t in product(range(2),repeat=5))]
        assert safe[low]
    base = [5 if i in med else 7 for i in range(10)] + [3,3]
    for b in boxes(3):
        if b[10] > b[11]: continue  # turn 7 canonicalized the light losses this way
        for match in (med, med[::-1]):
            cap = [x-y for x,y in zip(base,b)]
            for h,j in enumerate(match): cap[j] += cap[10+h]
            if max(cap[:10]) <= 7:
                recovered[b[10:]] += 1  # certified by full's empty zero layers

    # Restore actual multiplicities for one fixed ordered light assignment.
    # Label swapping is a bijection for the other assignment.
    stats = Counter()
    margin = 100
    for losses in range(4):
        for b in boxes(losses):
            cap = [x-y for x,y in zip(base,b)]
            for h,j in enumerate(med): cap[j] += cap[10+h]
            if max(cap[:10]) >= 8: continue  # eight congruent packets give 64 terms
            stats["boxes",losses] += 1
            r = 25-8*losses
            if losses == 3:
                low, = [i for i in range(10) if cap[i]==6]
                assert safe[low] and r == 1
                # Every remainder is >=6, so both 4+4 choices are available.
                stats["actual",losses] += remainder_ways(12,r)
            else:
                assert losses == 2 and cap[:10] == [7]*10
                # Enumerate residual deficits on the two medium-light pairs;
                # count every completion on the other eight labels exactly.
                for ds in product(range(8),repeat=4):
                    n = remainder_ways(8,r-sum(ds))
                    if not n: continue
                    best = max(14-ds[0]-ds[1],14-ds[2]-ds[3])
                    margin = min(margin,best)
                    assert best >= 8  # some mixed eight fits in unused remainders
                    stats["actual",losses] += n
    print("case",cid,"maximal packet box N8=N40=0;",
          "restored counts per ordered matching",sorted(stats.items()),
          "minimum larger pair-remainder total at two losses",margin,flush=True)

expected = {(0,0):32,(0,1):36,(0,2):4,(0,3):0,(1,1):40,(1,2):4}
assert all(recovered[k]==v for k,v in expected.items()) and sum(recovered.values())==116
print("independently recovered turn-7 assignments by light loss",sorted(recovered.items()),
      "total",sum(recovered.values()))
```
