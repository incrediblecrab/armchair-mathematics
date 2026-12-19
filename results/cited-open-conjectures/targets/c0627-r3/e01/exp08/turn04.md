```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import reduce
from operator import xor
from math import comb
import numpy as np

# Lift every permanently heavy-obstructed rank-5 support into rank 6:
# double two projected vertices (both lifts), independently lift the other eight.
V = range(32)
maps = [tuple(b ^ sum(((v >> i) & 1) << pi[i] for i in range(5)) for v in V)
        for pi in permutations(range(5)) for b in V]

def basis(U):
    span = {0}
    for v in U[1:]:
        span |= {z ^ v ^ U[0] for z in span}
    return len(span) == 16

domain = {tuple(sorted((*U, *(31 ^ v for v in U))))
          for U in combinations(range(16), 5) if basis(U)}
assert len(domain) == 2688
# For these supports, write z_i = bottom multiplicity minus opposite multiplicity.
# The zero-sum length condition implies (1,U) z = 0 mod q. The matrix is
# invertible mod 2, so z=0 mod q, hence z=0. Then the top slice has length
# 5q/2, not divisible by q. Thus these are precisely the 2688 permanent failures.
sz = [np.array([j for j in range(4096) if j.bit_count() == t])
      for t in range(13)]

def test4(H):
    low = np.zeros((len(H), 4096), dtype=np.uint8)
    carry = np.zeros_like(low)
    for i in range(12):
        w = 1 << i
        v = H[:, i:i+1]
        low[:,w:2*w] = low[:,:w] ^ v
        carry[:,w:2*w] = carry[:,:w] ^ (low[:,:w] & v)
    total = low[:,-1]
    a = np.flatnonzero(total != 0)
    eligible = len(a)
    for l in range(2, 7):
        if not len(a):
            break
        f = low[np.ix_(a, sz[l])].astype(np.uint64)
        masks = np.bitwise_or.reduce(np.uint64(1) << f, axis=1)
        ix = np.ix_(a, sz[2*l])
        target = (total[a,None] ^ carry[ix]).astype(np.uint64)
        ok = np.any((low[ix] == 0) & (((masks[:,None] >> target) & 1) != 0), axis=1)
        a = a[~ok]
    return eligible, a

P = [32**i for i in range(7)]
av = [1 + sum(P[i+1] for i in range(6) if v >> i & 1) for v in range(64)]
parity = sum(P)
def digit_layers(H):
    S = {0}
    for v in H:
        S |= {s + av[v] for s in S}
    B = defaultdict(list)
    for s in S:
        B[s & parity].append(s)
    finish = {(s & parity, s % 32) for s in S}
    R = {0}
    for n in range(1, 4):
        if any((c & parity, 12 - c % 32) in finish for c in R):
            return n
        if n < 3:
            R = {(c+s)//2 for c in R for s in B[c & parity]}
    return None

result = Counter()
hard = []
raw = 0
lifts = ((np.arange(256, dtype=np.uint16)[:,None] >> np.arange(8)) & 1).astype(np.uint8)*32
while domain:
    h = min(domain)
    images = [tuple(sorted(f[v] for v in h)) for f in maps]
    orb = set(images)
    domain -= orb
    w = len(orb)
    stab = [f for f, u in zip(maps, images) if u == h]
    failures = set()
    eligible = 0
    for a,b in combinations(h, 2):
        others = np.array([v for v in h if v not in (a,b)], dtype=np.uint8)
        cols = np.broadcast_to(np.array([a,a+32,b,b+32],dtype=np.uint8),(256,4))
        H = np.concatenate((cols, others+lifts), axis=1)
        for batch in (H[:128], H[128:]):
            e,bad = test4(batch)
            eligible += e
            failures.update(tuple(sorted(map(int,batch[j]))) for j in bad)
    f4 = len(failures)
    result[2] += w*(eligible-f4)
    raw += w*45*256
    n8 = 0
    while failures:
        H = min(failures)
        orb6 = {tuple(sorted(f[v & 31] + ((v & 32) ^ flip) for v in H))
                for f in stab for flip in (0,32)}
        assert orb6 <= failures
        failures -= orb6
        first = digit_layers(H)
        assert first in (3,None)
        count = w*len(orb6)
        result[first] += count
        if first is None:
            hard.append((H,count))
            n8 += len(orb6)
    print("base, base orbit, eligible lifts per base, q4 and q8 heavy failures:",
          h,w,eligible,f4,n8,flush=True)
assert raw == 2688*comb(10,2)*256
print("rank-6 labeled heavy supports before XOR filter:",raw)
print("eligible by first heavy exponent (None means not yet at q=8):",dict(result))
print("unresolved lift orbits, first 20 (H, weight):",len(hard),hard[:20])
```
