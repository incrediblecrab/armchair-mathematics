```python
from collections import Counter, defaultdict
from itertools import permutations
from math import comb
import numpy as np

# Regenerate every q=4 unpadded exception. The cube reflections used here
# preserve an UNPADDED zero sum of length 20; they need not fix the padding.
def exceptions():
    masks = np.arange(65536, dtype=np.uint32)
    wt = np.array([s.bit_count() for s in range(65536)], dtype=np.uint8)
    sl = [np.flatnonzero(wt == a) for a in range(11)]
    images = []
    for p in permutations(range(4)):
        perm = [sum(((v >> i) & 1) << p[i] for i in range(4)) for v in range(16)]
        for t in range(16):
            lo, hi = [0], [0]
            for i in range(8):
                lo += [s | (1 << (perm[i] ^ t)) for s in lo]
                hi += [s | (1 << (perm[i+8] ^ t)) for s in hi]
            images.append(np.array(lo, dtype=np.uint16)[masks & 255] |
                          np.array(hi, dtype=np.uint16)[masks >> 8])
    images = np.array(images)
    canonical = images.min(axis=0)
    vertices = [tuple(i for i in range(16) if s >> i & 1) for s in range(65536)]
    sub = [np.array([s for s in range(1024) if s.bit_count() == j]) for j in range(11)]
    bad = []
    total = missed = 0
    for a in range(6):
        pool = sl[10-a]
        for A in sl[a]:
            if canonical[A] != A:
                continue
            orbit = images[np.ix_(np.flatnonzero(images[:, A] == A), pool)]
            first = orbit.min(axis=0) == pool
            Bs = pool[first]
            weights = (2 if a < 5 else 1) * (384 // (orbit[:, first] == Bs).sum(axis=0))
            total += int(weights.sum())
            for start in range(0, len(Bs), 256):
                bb = Bs[start:start+256]
                C = np.array([vertices[A] + tuple(16+i for i in vertices[B]) for B in bb],
                             dtype=np.uint8)
                n = len(C)
                parity = np.zeros((n, 1024), dtype=np.uint8)
                carry = np.zeros_like(parity)
                for i in range(10):
                    t = 1 << i
                    v = C[:, i:i+1]
                    parity[:, t:2*t] = parity[:, :t] ^ v
                    carry[:, t:2*t] = carry[:, :t] ^ (parity[:, :t] & v)
                remaining = np.flatnonzero(parity[:, -1] != 0)
                for u in (4, 6, 8, 10, 2):
                    if not len(remaining):
                        break
                    sel = remaining[:, None]
                    ok = np.zeros((len(sel), 32), dtype=bool)
                    row = np.arange(len(sel))[:, None]
                    ok[row, parity[sel, sub[u//2]]] = True
                    anc = carry[sel, sub[u]] ^ parity[sel, -1]
                    possible = (parity[sel, sub[u]] == 0) & ok[row, anc]
                    remaining = remaining[~possible.any(axis=1)]
                for k in remaining:
                    bad.append(tuple(map(int, C[k])))
                    missed += int(weights[start+k])
    assert (total, missed, len(bad)) == (comb(32,10), 52608, 159)
    return bad

def padded_carry(cols):
    # The low five bits hold length; five more 5-bit lanes hold coordinates.
    parity = sum(1 << (5*i) for i in range(6))
    sums = [0]
    for v in cols:
        d = 1 + sum(((v >> i) & 1) << (5*(i+1)) for i in range(5))
        sums += [s+d for s in sums]
    masks = {s:i for i,s in enumerate(sums)}
    buckets = defaultdict(list)
    for s,mask in masks.items():
        buckets[s & parity].append((s,mask))
    states = {j:(j,0) for j in range(6)}
    seen = {frozenset((c,j) for c,(j,_) in states.items()):0}
    hist = []
    while True:
        n = len(hist)+1
        nxt = {}
        for c,(j,path) in states.items():
            for d,mask in buckets[c & parity]:
                z = (c+d) >> 1
                if z not in nxt or j < nxt[z][0]:
                    nxt[z] = j, path | (mask << (10*(n-1)))
        states = nxt
        best = min((v for c,v in states.items() if c & 31 == 5), default=None)
        if best is None:
            return ('MISS', n), hist + [(len(states),None,None)]
        j,path = best
        q = 1 << n
        x = tuple(sum(((path >> (10*t+i)) & 1) << t for t in range(n)) for i in range(10))
        assert max(x) < q and sum(x)+j == 5*q
        assert all(sum(xi*((v >> i)&1) for xi,v in zip(x,cols)) % q == 0 for i in range(5))
        hist.append((len(states),j,x))
        if j == 0:
            return ('scale',n), hist
        signature = frozenset((c,v[0]) for c,v in states.items())
        if signature in seen:
            return ('cycle',seen[signature],n), hist
        seen[signature] = n

bad = exceptions()
# Restore every translated origin separately. Only coordinate permutations
# are used to identify PADDED instances, since they fix the zero vector.
Ps = [tuple(sum(((v >> i) & 1) << p[i] for i in range(5)) for v in range(32))
      for p in permutations(range(5))]
covered = set()
outcomes, no_origin, profiles, classes = Counter(), Counter(), Counter(), Counter()
examples = {}
full_orbits = 0
for rep in bad:
    if rep in covered:
        continue
    full_orbits += 1
    for t in range(32):
        cols = tuple(sorted(v ^ t for v in rep))
        if cols in covered:
            continue
        orb = {tuple(sorted(p[v] for v in cols)) for p in Ps}
        assert orb.isdisjoint(covered)
        covered.update(orb)
        outcome,h = padded_carry(cols)
        classes[outcome] += 1
        outcomes[outcome] += len(orb)
        if 0 not in cols:
            no_origin[outcome] += len(orb)
        profiles[tuple(row[1] for row in h)] += len(orb)
        examples.setdefault(outcome,(cols,h))
        if outcome[0] == 'MISS' and classes[outcome] == 1:
            print("CANDIDATE r=k=5, q=",1 << outcome[1],"columns=",cols,"layers=",h,flush=True)
assert len(covered) == 52608 and sum(no_origin.values()) == 36168
print("Exceptional full cube orbits:",full_orbits,"coordinate-permutation orbits:",sum(classes.values()))
print("Outcomes among 52608 labeled exceptions:",sorted(outcomes.items()))
print("Outcomes among 36168 exceptions avoiding zero:",sorted(no_origin.items()))
print("Minimum-padding profiles among exceptions:",sorted(profiles.items(),key=str))
for o,(cols,h) in sorted(examples.items()):
    print("example",o,"columns=",cols,"(states,padding,multiplicities)=",h)
```
