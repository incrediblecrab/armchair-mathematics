```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
import numpy as np

# Every full-rank generated cyclic model occurs in this sweep. We also
# count lower-rank models occurring here, without treating 189 as a bound
# on those models. Group only by data sufficient for the local bound.
def anchor_bound(n, D):
    ids = {}
    delta = [[ids.setdefault((x-y) % n, len(ids)) for y in D] for x in D]
    singles = [sum(1 << d for d in row) for row in delta]
    P = [0]*1024
    for H in range(1,1024):
        b = H & -H
        m = singles[b.bit_length()-1]
        P[H] = m if b == H else m & P[H-b]
    freq = Counter(P[1:])
    assert 0 not in freq
    anchors = set()
    for m in freq:
        if m.bit_count() >= 2:
            i = next(i for i,s in enumerate(singles) if m&s == m)
            anchors.add(tuple(j for j,d in enumerate(delta[i]) if m >> d & 1))
    bysize = {k: [(m,w) for m,w in freq.items() if m.bit_count() >= k]
              for k in {len(J) for J in anchors}}
    U = 0
    for J in anchors:
        eligible = bysize[len(J)]
        val = 1
        for pos,j in enumerate(J):
            earlier = sum(1 << delta[j][l] for l in J[:pos])
            val += sum(w for m,w in eligible if not m & earlier)
        U = max(U,val)
    return U

def sweep(L):
    X = [(j, int(i==1), int(i==2)) for i,l in enumerate(L) for j in range(l)]
    V = {(x-y,i-j,h-k) for x,i,h in X for y,j,k in X}
    groups = defaultdict(set)
    for (x,i,h),(y,j,k) in combinations(V,2):
        p,q,r = x-y,i-j,h-k
        if (q,r) < (0,0):
            p,q,r = -p,-q,-r
        if (q,r) != (0,0):
            groups[q,r].add(p)
    directions = sorted(groups)
    assert len(directions) <= 9
    # In a direction (q,r), record zero for no equality or the index of
    # the least killed offset. All other killed offsets are congruent to
    # that offset modulo ord(s). Six bits per direction suffice.
    offsets = {d: sorted(groups[d]) for d in directions}
    diameter = max(max(p)-min(p) for p in offsets.values())
    stepcap = max(diameter, max(abs(x-y) for x,i,h in V for y,j,k in V)) + 1
    assert stepcap < 64 and all(len(p)<64 for p in offsets.values())
    cache = {}
    totals, by_n, live_classes, examples = Counter(), Counter(), set(), []
    extra_small, extra_small_live = 0, 0
    maxU = 0
    for n in range(10,190):
        a,b = np.indices((n,n),dtype=np.int32).reshape(2,-1)
        abg = np.gcd(a,b)
        residues = {d: (-d[0]*a-d[1]*b) % n for d in directions}
        for s in range(1,n):
            if n%s or n//s < max(4,max(L)):
                continue
            order = n//s
            keys = np.full(n*n,min(order,stepcap),dtype=np.uint64)
            for j,d in enumerate(directions,1):
                lut = np.zeros(n,dtype=np.uint64)
                for i,p in reversed(list(enumerate(offsets[d],1))):
                    lut[p*s % n] = i << (6*j)
                keys |= lut[residues[d]]
            indices = np.flatnonzero(np.gcd(abg,s) == 1) if s != 1 else np.arange(n*n)
            unique, first, cnts = np.unique(keys[indices], return_index=True, return_counts=True)
            for key,idx,cnt in zip(unique.tolist(), indices[first].tolist(), cnts.tolist()):
                if key not in cache:
                    A,B = divmod(idx,n)
                    D = tuple((j*s+i*A+h*B) % n for j,i,h in X)
                    if len(set(D)) != 10:
                        cache[key] = (False,False,0)
                    else:
                        good = sum((x+s)%n in D for x in D) == 7
                        cache[key] = (True,good,anchor_bound(n,D))
                injective,good,U = cache[key]
                if not good:
                    if injective and n <= 32:
                        extra_small += cnt
                        extra_small_live += cnt*(U >= 1025)
                    continue
                totals["valid tuples"] += cnt
                maxU = max(maxU,U)
                if U >= 1025:
                    by_n[n] += cnt
                    totals["live tuples"] += cnt
                    live_classes.add(key)
                    if len(examples) < 3 or n > examples[-1][0]:
                        A,B = divmod(idx,n)
                        examples.append((n,s,A,B,U))
    assert totals["live tuples"] == sum(by_n.values())
    print(L,"valid normalized (n,s,a,b)",totals["valid tuples"],
          "valid difference signatures",sum(int(z[1]) for z in cache.values()),
          "local-bound survivors (tuples,signatures)",(totals["live tuples"],len(live_classes)),
          "largest U",maxU,
          "live tuples by order bands [10,20],[21,32],[33,64],[65,128],[129,189]",
          tuple(sum(v for n,v in by_n.items() if lo<=n<=hi)
                for lo,hi in [(10,20),(21,32),(33,64),(65,128),(129,189)]),
          "largest live order and example",examples[-1:] or None,
          "additional small upper-target tuples (all,live)",(extra_small,extra_small_live),
          flush=True)

for L in [(8,1,1),(7,2,1),(6,3,1),(6,2,2),(5,4,1),(5,3,2),(4,4,2),(4,3,3)]:
    sweep(L)
```
