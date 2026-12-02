```python
from collections import Counter
import random
import numpy as np

def span(vectors):
    s = 1  # bit i means vector i is in the span
    for a in vectors:
        if not (s >> a) & 1:
            t = s
            while t:
                b = t & -t
                s |= 1 << ((b.bit_length() - 1) ^ a)
                t -= b
    return s

def cover_certificate(q, lines, incident):
    # A full-rank labeling on every line partitions the weighted mask
    # vertices (one copy per point set) into exactly 2^(q*q) anticliques.
    rng = random.Random(73109 + q)
    k, v = q + 1, len(lines)
    for restart in range(90):
        labels = rng.sample(range(1, 1 << k), v)
        deficits = [k + 1 - span(labels[j] for j in L).bit_count().bit_length()
                    for L in lines]
        for step in range(500):
            bad = [i for i, d in enumerate(deficits) if d]
            if not bad:
                return labels
            p = rng.choice(lines[rng.choice(bad)])
            ids = incident[p]
            spans = [span(labels[j] for j in lines[i] if j != p) for i in ids]
            opts = [a for a in range(1, 1 << k) if a != labels[p]]
            costs = [sum((s >> a) & 1 for s in spans) for a in opts]
            best = min(costs)
            a = (rng.choice(opts) if rng.randrange(15) == 0 else
                 rng.choice([a for a, c in zip(opts, costs) if c == best]))
            labels[p] = a
            for i, s in zip(ids, spans):
                deficits[i] = k - (s.bit_count().bit_length() - 1) - (1 - ((s >> a) & 1))
    return None

def or_table(items):
    a = np.zeros(1, dtype=np.uint32)
    for m in items:
        a = np.concatenate((a, a | np.uint32(m)))
    return a

for q, B in [(3, (0,1,3,9)), (4, (0,1,4,14,16)), (5, (0,1,3,8,12,18))]:
    v = q*q + q + 1
    assert sorted((a-b) % v for a in B for b in B if a != b) == list(range(1, v))
    lines = [tuple((a+i) % v for a in B) for i in range(v)]
    incident = [[i for i, L in enumerate(lines) if p in L] for p in range(v)]
    # By rotation every nonempty witness mask has a copy containing line 0.
    # Enumerate that star and accumulate the exact multiplicity of each mask.
    outside = [sum(1 << i for i in incident[p]) for p in range(v) if p not in B]
    mid = len(outside)//2
    lo, hi = or_table(outside[:mid]), or_table(outside[mid:])
    full = np.uint32((1 << v) - 1)
    weights = Counter()
    for j in range(0, len(hi), 64):
        m, c = np.unique(full ^ (hi[j:j+64,None] | lo), return_counts=True)
        weights.update(dict(zip(map(int, m), map(int, c))))
    assert sum(weights.values()) == 1 << (q*q) and all(m & 1 for m in weights)
    distinct, mass = Counter(), Counter()
    for m, w in weights.items():
        distinct[m.bit_count()] += 1
        mass[m.bit_count()] += w
    def global_sum(hist):
        assert all(v*x % k == 0 for k,x in hist.items())
        return sum(v*x//k for k,x in hist.items())
    print("q,B", q,B, "distinct nonempty masks",global_sum(distinct),
          "point sets with witnesses",global_sum(mass),
          "weight of line-0 clique",sum(weights.values()),flush=True)
    labels = cover_certificate(q, lines, incident)
    if labels is None:
        print("No matching upper certificate found in this run",flush=True)
    else:
        restrictions = [sum(((a & x).bit_count() % 2) << j for j,x in enumerate(labels))
                        for a in range(1, 1 << (q+1))]
        Lbits = [sum(1 << p for p in L) for L in lines]
        assert len(set(restrictions)) == len(restrictions)
        assert all(h & L for h in restrictions for L in Lbits)
        print("upper certificate labels in point order", labels,
              "nonzero shifts checked",len(restrictions),
              "lines hit by each",v,"exact optimum",1 << (q*q),flush=True)
```
