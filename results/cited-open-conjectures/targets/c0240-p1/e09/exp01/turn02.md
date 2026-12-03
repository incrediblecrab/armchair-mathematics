```python
from collections import Counter
from itertools import combinations, product
from math import gcd
import numpy as np

n, target = 15, 1025
allbits = (1 << n) - 1

def rot(x, t):
    return ((x << t) & allbits) | (x >> (n-t))

def orbit(x):
    return min(rot(x, t) for t in range(n))

def mask_test(D):
    placements = {}
    block = sum(1 << x for x in D)
    for t in range(n):
        b = rot(block, t)
        s = b
        while True:
            placements[s] = placements.get(s, 0) | (1 << t)
            if not s:
                break
            s = (s-1) & b
    weights = Counter(placements.values())
    assert sum(weights.values()) == len(placements)
    assert sum(p.bit_count()*w for p,w in weights.items()) == n*1024
    # A singleton placement mask forces a full star. Otherwise anchor
    # a minimum-cardinality mask, up to simultaneous cyclic translation.
    anchors = {orbit(p) for p in weights if p.bit_count() >= 2}
    largest_initial = largest_terminal = rounds = 0
    unresolved = []
    for a in sorted(anchors):
        k = a.bit_count()
        p = np.array([s for s in weights if s & a and s.bit_count() >= k],
                     dtype=np.int64)
        w = np.array([weights[int(s)] for s in p], dtype=np.int64)
        total = int(w.sum())
        largest_initial = max(largest_initial, total)
        steps = 0
        while total >= target:
            # At mask s, exactly the submasks of its complement conflict.
            z = np.zeros(1 << n, dtype=np.int64)
            z[p] = w
            for i in range(n):
                u = z.reshape(-1, 2, 1 << i)
                u[:,1,:] += u[:,0,:]
            keep = total - z[allbits ^ p] >= target
            if keep.all():
                unresolved.append((a, k, len(p), total))
                break
            if not np.any(p[keep] == a):
                total = 0
                break
            p,w = p[keep],w[keep]
            total = int(w.sum())
            steps += 1
        rounds = max(rounds, steps)
        largest_terminal = max(largest_terminal, total)
    return (len(placements),len(weights),len(anchors),largest_initial,
            largest_terminal,rounds,unresolved)

def affine_key(D):
    return min(tuple(sorted((u*x+t)%n for x in D))
               for u in range(1,n) if gcd(u,n)==1 for t in range(n))

cores = {}
for c in (2,3):
    d,e = sorted(set(range(5)) - {0,1,c})
    for v,w in product(range(3), repeat=2):
        D = [0,5,10,1,6,11,c,c+5,d+5*v,e+5*w]
        cores.setdefault(affine_key(D), []).append((c,v,w))
assert sum(map(len,cores.values())) == 18
print("q=5: number of affine classes",len(cores))
print("D; lifts; holes, masks, anchors, largest initial/terminal pool weights,",
      "max completed pruning rounds, unresolved anchors")
for D,reps in sorted(cores.items()):
    print(D, len(reps), mask_test(D), flush=True)

# For the other profiles, check the exact local encoders used to
# split an arbitrary family of holes. Bits that can differ only on
# full fibers will be bounded using the block of full quotient fibers.
pc = lambda x: x.bit_count() % 2
cc = lambda x: (x & 3) ^ (3 if x & 4 else 0)
for label,outer,inner,sizes in (
    ("3 full + 1 singleton", pc, lambda x:x & 3, (3,3,3,1)),
    ("2 full + 2 doubles", cc, lambda x:x >> 2, (3,3,2,2))
):
    assert len({(outer(x),inner(x)) for x in range(8)}) == 8
    forbidden = []
    for size in sizes:
        forbidden.append(all(outer(x)!=outer(y)
                             for b in range(8) if b.bit_count()==size
                             for x,y in combinations([s for s in range(8)
                                                      if s & ~b == 0],2)))
    outer_bits = (len(set(map(outer,range(8))))-1).bit_length()
    inner_bits = (len(set(map(inner,range(8))))-1).bit_length()
    exponent = outer_bits*len(sizes) + inner_bits*forbidden.count(False)
    print(label, "equal outer label forces equal word by fiber:",forbidden,
          "projected-block exponents:",outer_bits*len(sizes),
          inner_bits*forbidden.count(False),"bound:",2**exponent)
```
