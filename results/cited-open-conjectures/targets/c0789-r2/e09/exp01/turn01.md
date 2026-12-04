```python
from collections import defaultdict, Counter

def rotations(x):
    return [x[i:] + x[:i] for i in range(len(x))]

def corr(x, y):
    p = len(x)
    return tuple(sum(x[i] * y[(i + t) % p] for i in range(p))
                 for t in range(p))

def min_energy(weight, p):
    a, r = divmod(weight, p)
    return (p-r)*a*a + r*(a+1)**2

def profiles(p, weight, energy_bound):
    cap = 77 // p
    def gen(left, slots, budget, prefix):
        if not slots:
            if not left:
                yield tuple(prefix)
            return
        if left > slots*cap or min_energy(left, slots) > budget:
            return
        for a in range(min(left, cap) + 1):
            yield from gen(left-a, slots-1, budget-a*a, prefix+[a])
    buckets = defaultdict(list)
    for x in gen(weight, p, energy_bound, []):
        orbit = rotations(x)
        if x == min(orbit):
            buckets[corr(x, x)[:p//2+1]].append((x, len(set(orbit))))
    return buckets

for p in (7, 11):
    baseline = 2*(77//p)
    target = (16 + baseline,) + (baseline,)*(p//2)
    L = profiles(p, 11, target[0]-min_energy(7, p))
    S = profiles(p, 7, target[0]-min_energy(11, p))
    classes = row_reps = labeled_rows = labeled_quads = compatible_classes = 0
    for u, large in L.items():
        small = S.get(tuple(a-b for a,b in zip(target,u)), ())
        if not small:
            continue
        classes += 1
        row_reps += len(large)*len(small)
        labeled_rows += sum(n for _,n in large)*sum(n for _,n in small)
        # Column Gram forces A,D to have identical autocorrelations,
        # and likewise B,C. Count (A,C) and (D,B) by cross-correlation.
        hist = Counter()
        for a, na in large:
            for c, nc in small:
                key = min(rotations(corr(a,c)))
                hist[key] += na*nc
        subtotal = 0
        for key, n in hist.items():
            partner = min(rotations(tuple(baseline-key[-t % p] for t in range(p))))
            orbit_size = len(set(rotations(key)))
            assert n % orbit_size == 0
            subtotal += (n//orbit_size)*hist[partner]
        compatible_classes += bool(subtotal)
        labeled_quads += subtotal
    print("mod", p, "row Gram target", target,
          "complementary autocorrelation classes", classes,
          "first-row pairs up to independent shifts", row_reps,
          "labeled first-row pairs", labeled_rows,
          "classes surviving cross Gram", compatible_classes,
          "labeled four-block profiles satisfying every projected shift", labeled_quads,
          flush=True)
```
