```python
from collections import Counter
from itertools import combinations_with_replacement

def shape(q, a, sign):
    return tuple((u + sign*v) % (2*q) for u in (0, 1, q) for v in (0, 2, a))

def shifts(D, n, X):
    return tuple(t for t in range(n) if all((x-t) % n in D for x in X))

def overlaps(D, n):
    return tuple(sum((x-t) % n in D for x in D) for t in range(n))

for s, expected in [(1, (0, 13, 25)), (-1, (4,))]:
    D = shape(13, 5, s)
    w = shifts(D, 26, (0, 2, 5))
    print("seed sign,D,W:", s, sorted(D), w, flush=True)
    assert w == expected

triples = tuple(combinations_with_replacement(range(9), 3))
def pattern(D, n):
    labels = {}
    return bytes(labels.setdefault((D[i]+D[j]+D[k]) % n, len(labels))
                 for i, j, k in triples)

def members(bits):
    out = []
    while bits:
        b = bits & -bits
        out.append(b.bit_length()-1)
        bits -= b
    return tuple(out)

def solve_pools(D, n):
    # Every nontrivial downset can be translated to contain the hole {0}.
    # Generate its entire candidate pool once, retaining ALL witness shifts.
    allw = (1 << n)-1
    pointw = [sum(1 << ((x-d) % n) for d in D) for x in range(n)]
    w0 = pointw[0]
    masks = {}
    for t in members(w0):
        layer = [(0, allw)]
        for d in D:
            x = (d+t) % n
            bit, wx = 1 << x, pointw[x]
            layer += [(h | bit, w & wx) for h, w in layer]
        masks.update(layer)
    assert all(w & w0 for w in masks.values())
    eligible = {h:w for h,w in masks.items() if w.bit_count() >= 3}
    profiles = Counter((w & w0, w.bit_count()) for w in eligible.values())
    anchors = {}
    for h, w in eligible.items():
        if h & 1:
            anchors.setdefault(w, h)
    # Any minimum-mask nonempty anchor can itself be translated to contain 0.
    # Its compatible holes are then already in this one pool.
    by_m = {}
    for w, h in anchors.items():
        m = w.bit_count()
        k = sum(v for (p, r), v in profiles.items() if r >= m and p & w)
        if m not in by_m or k > by_m[m][0]:
            by_m[m] = k, members(h), members(w)
    best = max(by_m.values(), key=lambda record: record[0])
    return len(eligible), best, {m:z[0] for m,z in sorted(by_m.items())}

# A triple-sum equality is b*a+c=h*q with |b|<=3, |c|<=9
# and a prescribed parity of h. Two nonparallel such lines intersect
# only at q<=54, by the integer determinant bound 2*3*9.
# Above 54 each exceptional line has a representative in 55..60:
# choose the same q modulo 2*|b|. With b>0 necessarily 0<=h<=b;
# for 0<h<b both range inequalities on a are automatic above 54.
# The endpoints have constant a or constant q-a. (55,13) is generic.
cache, reps, rows = {}, {}, {}
for q in range(13, 62, 2):
    n = 2*q
    for a in range(5, q-1):
        plus, minus = shape(q, a, 1), shape(q, a, -1)
        ov = overlaps(plus, n)
        assert ov == overlaps(minus, n) and max(ov[1:]) < 9
        for s, D in [(1, plus), (-1, minus)]:
            assert len(set(D)) == 9
            key = (s, pattern(D, n))
            if key not in cache:
                reps[key] = (q, a, s)
                cache[key] = solve_pools(D, n)
            rows[q,a,s] = key

for s in (1, -1):
    keys = [k for k in cache if k[0] == s]
    print("sign, labeled parameters, distinct patterns:", s,
          sum(p[2] == s for p in rows), len(keys))
    for metric in (0, 1):
        def score(k):
            return cache[k][0] if metric == 0 else cache[k][1][0]
        ranked = sorted(keys, key=lambda k:(-score(k), reps[k]))
        print("ranking:", ["singleton pool with >=3 witnesses",
                           "largest actual minimum-anchor pool, m>=3"][metric])
        for k in ranked[:5]:
            print("  representative, singleton pool, (peak,anchor,shifts), peaks by m:",
                  reps[k], *cache[k])
    print("seed result:", cache[rows[13,5,s]])
    print("patterns needing more than minimum-anchor counting:",
          [(reps[k], cache[k][1][0]) for k in keys if cache[k][1][0] > 512])
distinct_pairs = {(rows[q,a,1], rows[q,a,-1]) for q,a,s in rows if s == 1}
print("paired pattern types:", len(distinct_pairs),
      "different singleton-pool sizes:",
      sum(cache[k][0] != cache[l][0] for k,l in distinct_pairs),
      "different minimum-anchor peaks:",
      sum(cache[k][1][0] != cache[l][1][0] for k,l in distinct_pairs))
```
