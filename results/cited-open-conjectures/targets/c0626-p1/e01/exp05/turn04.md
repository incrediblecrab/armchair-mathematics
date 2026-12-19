```python
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np

# Every nonpure cycle can be rotated to put a nonpure site last. Test
# whether its core alone has a witness, allowing partial length deviations
# from two per site to move both up and down in a bounded interval.
pairs = list(combinations_with_replacement(range(3), 2))
types = [p+q for p in pairs for q in pairs]
s = (1, 1, -1, -1)
pure = [all((bj-b[0]*sj) % 3 == 0 for bj,sj in zip(b,s)) for b in types]
bits = (1 << np.arange(9)).reshape(3,3)
def enc(R):
    return np.sum((R != 0)*bits, axis=(-2,-1)).astype(np.int32)
U = ((np.arange(512)[:,None,None] & bits) != 0).astype(np.int32)
mul = enc(U[:,None] @ U[None,:])
diag = int(enc(np.eye(3, dtype=int)))
R = np.zeros((36,5,3,3), dtype=np.int32)
for t,b in enumerate(types):
    for mask in range(16):
        J = [j for j in range(4) if mask >> j & 1]
        R[t,len(J),-sum(s[j] for j in J)%3,sum(b[j] for j in J)%3] = 1
L = enc(R)
started = monotonic()

def experiment(H):
    n = 2*H+1
    cur = np.array([diag << (9*H)], dtype=np.int64)
    layers = []
    def unpack(st):
        return [((st >> (9*i)) & 511).astype(np.int32)[:,None] for i in range(n)]
    def at(X, j):
        a = np.zeros((len(X[0]),36), dtype=np.int32)
        for i in range(max(0,j-2), min(n,j+3)):
            a |= mul[X[i], L[:,2+j-i]]
        return a
    counts = {}
    for r in range(1,33):
        bad = 0
        nxt = []
        for off in range(0,len(cur),768):
            X = unpack(cur[off:off+768])
            target = at(X,H+1)
            bad += int(np.count_nonzero((target[:,np.logical_not(pure)] & diag) == 0))
            out = np.zeros(target.shape, dtype=np.int64)
            for j in range(n):
                y = target if j == H+1 else at(X,j)
                out |= y.astype(np.int64) << (9*j)
            nxt.append(np.unique(out))
        counts[r] = bad
        nxt = np.unique(np.concatenate(nxt))
        print("corridor, rank, prefix states, nonpure-last misses:", H,r,len(cur),bad,
              flush=True)
        layers.append(cur)
        hit = next((i for i,x in enumerate(layers) if np.array_equal(nxt,x)), None)
        if hit is not None:
            print("prefix-layer preperiod, period:",hit,r-hit,flush=True)
            from math import lcm
            period = r-hit
            def misses(k):
                j = k-1
                return counts[1 + (j if j < hit else hit+(j-hit)%period)]
            checks = [k for k in range(7,hit+2+lcm(9,period)+7,9)]
            print("r=7 mod 9 representatives and misses:",
                  [(k,misses(k)) for k in checks],flush=True)
            return all(misses(k)==0 for k in checks)
        cur = nxt
        if len(cur)>350000 or monotonic()-started>125:
            print("layer limit; no closure claim",flush=True)
            return False
    return False

if not experiment(1) and monotonic()-started < 135:
    experiment(2)
```
