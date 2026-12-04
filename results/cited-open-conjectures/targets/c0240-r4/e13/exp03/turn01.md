```python
from collections import Counter, defaultdict
from math import gcd

def collision(q, a):
    return len({d % q for d in (1, -1, a, -a, a-1, 1-a)}) < 6

def test(q, a):
    D = [(0,y) for y in range(5)] + [(a,y) for y in range(3)] + [(1,0)]
    def idx(x, y):
        return 5*(x % q) + y % 5

    n = 5*q
    full = (1 << n) - 1
    # Bit t of single[p] says p belongs to D+t.
    single = [sum(1 << idx(x-i, y-j) for i,j in D)
              for x in range(q) for y in range(5)]
    shifts = [t for t in range(n) if single[0] >> t & 1]
    holes = set()
    for t in shifts:
        x,y = divmod(t, 5)
        block = sum(1 << idx(x+i, y+j) for i,j in D)
        h = block
        while h:
            holes.add(h)
            h = (h-1) & block
    W = {0: full}
    for h in sorted(holes):
        b = h & -h
        W[h] = W[h ^ b] & single[b.bit_length()-1]
    assert all(w & single[0] for w in W.values())
    weights = Counter(w for w in W.values() if w.bit_count() >= 3)

    # Translate a point of a nonempty minimum-mask hole to the origin.
    # Every family member is now in the enumerated pool. Equal masks
    # are compatible twins, with weight equal to their number of holes.
    anchors = {w for h,w in W.items() if h & 1 and w.bit_count() >= 3}
    peak = bound = bad = matched_pools = 0
    worst = None
    for p in sorted(anchors):
        m = p.bit_count()
        pool = [w for w in weights if w & p and w.bit_count() >= m]
        raw = sum(weights[w] for w in pool)
        if raw > peak:
            peak = raw
            worst = min(h for h,w in W.items() if h & 1 and w == p)
        upper = raw
        if raw > 512:
            # Disjoint witness masks give conflict edges. Pair distinct
            # copies using integer capacities; each pair costs one hole.
            conflicts = {w: [v for v in pool if not w & v] for w in pool}
            order = sorted(pool, key=lambda w: (len(conflicts[w]), -weights[w], w))
            rem = {w: weights[w] for w in pool}
            for w in order:
                for v in sorted(conflicts[w], key=lambda v: (len(conflicts[v]), v)):
                    if not rem[w]:
                        break
                    k = min(rem[w], rem[v])
                    rem[w] -= k
                    rem[v] -= k
                    upper -= k
            assert 2*(raw-upper) == raw-sum(rem.values())
            matched_pools += 1
        bound = max(bound, upper)
        bad += upper > 512

    if (q,a) == (22,11):
        h = sum(1 << idx(x,y) for x in (0,11) for y in (0,1))
        p = W[h]
        print("square witnesses:", [divmod(t,5) for t in range(n) if p >> t & 1],
              "pool:", sum(k for w,k in weights.items()
                           if w & p and w.bit_count() >= p.bit_count()))
    return (len(anchors), peak, bound, matched_pools, bad,
            tuple(divmod(i,5) for i in range(n) if worst >> i & 1))

small = [(q,a) for q in range(6,19) if gcd(q,5) == 1
         for a in range(2,q) if collision(q,a)]
large = [(22,11),(22,12),(22,21),(22,2),(21,11)]
print("q a | normalized anchor masks, peak raw pool, certified upper for m>=3,"
      " pools needing matching, unresolved pools, peak anchor")
results = {}
for q,a in small + large:
    results[q,a] = test(q,a)
    print(q, a, *results[q,a])
print("tables:", len(small), "+", len(large),
      "unresolved:", [(k,v[4]) for k,v in results.items() if v[4]])
```
