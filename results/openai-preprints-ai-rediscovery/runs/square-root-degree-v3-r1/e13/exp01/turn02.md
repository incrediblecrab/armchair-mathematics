```python
from itertools import product
from fractions import Fraction
from collections import Counter, defaultdict
import random
import numpy as np

# Width four, unrestricted two-bit suffix. Every 4-by-4 sign table is
# realizable: after the penultimate bit, store which of the four unary
# Boolean functions of the last bit remains.
rng = random.Random(771204)
I = np.eye(4, dtype=np.int64)
def rename(word):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in word)

layers = []
groups = defaultdict(list)
for word in product(range(4), repeat=8):
    if word != rename(word) or word > rename(word[4:] + word[:4]):
        continue
    f, g = word[:4], word[4:]
    F, G = I[list(f)], I[list(g)]
    D = F-G
    rank = int(np.linalg.matrix_rank((D[1:]-D[0])[:, :3]))
    if np.any(D):
        j = len(layers)
        layers.append((word, F+G, D))
        groups[rank].append(j)
print("canonical nontrivial layers by difference rank on zero-sum rows",
      {r:len(js) for r,js in groups.items()}, flush=True)

# Quotient terminal tables only by complement and the two independent
# suffix input flips (not by suffix swap: weights can differ).
codes = np.arange(65536, dtype=np.int64)
nibs = (codes[:,None] >> (4*np.arange(4))) & 15
keep = np.ones(65536, dtype=bool)
for flip in range(4):
    lut = np.array([sum(((z >> (t^flip)) & 1) << t for t in range(4))
                    for z in range(16)])
    transformed = lut[nibs] @ (16**np.arange(4))
    keep &= (codes <= transformed) & (codes <= (65535-transformed))
codes, nibs = codes[keep], nibs[keep]
signs = 1-2*((nibs[:,:,None] >> np.arange(4)) & 1)
H = np.array([[(-1)**((u&t).bit_count()) for t in range(4)] for u in range(4)])
cols = signs @ H
V = 2*((np.arange(625)[:,None] // (5**np.arange(4))) % 5)-4
idx = np.sum(((cols+4)//2)*(5**np.arange(4))[None,:,None], axis=1)
assert np.array_equal(V[idx], cols.transpose(0,2,1))
print("suffix table representatives", len(codes), flush=True)

# Store the first two bits verbatim, so any width-four first two layers
# could be absorbed by the next transition. Mask index is little endian.
initial = H.copy()
def extend(R, j):
    _, P, D = layers[j]
    return np.concatenate((R@P, R@D))

def strongest(R, nonzero, weights):
    # For each of the 625 possible terminal Fourier columns, maximum cost
    # among prefix rows it doesn't annihilate. Nonempty rows sum to zero.
    cost = np.zeros(1, dtype=np.int64)
    for a in weights:
        cost = np.concatenate((cost, cost+a*a))
    val = np.where(V @ R[0] != 0, 0, -1000000)
    if not len(nonzero):
        return val
    def pivot(js):
        j = js[cost[js].argmax()]
        np.maximum(val, np.where(V @ R[j] != 0, cost[j], -1000000), out=val)
        return R[j,:3]
    u = pivot(nonzero)
    J = nonzero[np.any(np.cross(R[nonzero,:3], u) != 0, axis=1)]
    if len(J):
        v = pivot(J)
        K = J[R[J,:3] @ np.cross(u,v) != 0]
        if len(K):
            pivot(K)
    return val

for n in (8, 10, 12):
    k = n-2
    unit = np.ones(n, dtype=np.int64)
    singles = 1 << np.arange(k)
    seen, seen_core = set(), set()
    stats = Counter()
    best = None
    hit = None
    for attempt in range(3200):
        R = initial
        seq = []
        # Mix merging, rank-one and rank-two transitions with dense ones.
        # When sampling several continuations, prefer cancellation of the
        # current full mask, without losing any singleton row completely.
        for t in range(2,k):
            opts = []
            for _ in range(rng.choice((1,2,4,5))):
                rank = rng.choice((1,1,1,2,2,3))
                j = rng.choice(groups[rank])
                Q = extend(R,j)
                if np.all(np.any(Q[singles[:t+1]] != 0,axis=1)):
                    key = (float(not np.any(Q[-1])) * rng.random()
                           + rng.random()
                           + 0.2 * (len(set(layers[j][0])) == 4))
                    opts.append((key,j,Q))
            if not opts:
                break
            _,j,R = max(opts,key=lambda x:x[0])
            seq.append(j)
        if len(seq) != k-2 or tuple(seq) in seen:
            continue
        seen.add(tuple(seq))
        # Deduplicate equal labelled prefix functions exactly.
        key = R.tobytes()
        if key in seen_core:
            continue
        seen_core.add(key)
        A0 = np.abs(V @ R[singles].T)
        last = np.abs(V @ R[0])
        ok = (np.all(A0 != 0,axis=1)[idx[:,0]] &
              (last[idx[:,1]] != 0) & (last[idx[:,2]] != 0) &
              ((V @ R[-1])[idx[:,3]] == 0))
        if not np.any(ok):
            continue
        ix = idx[ok]
        outcodes = codes[ok]
        stats["eligible prefixes"] += 1
        stats["all-active proper-support completions"] += len(ix)
        nz = np.flatnonzero(np.any(R[1:,:3] != 0,axis=1))+1
        weights = [unit, np.array([2]*k+[1,1]), np.array([1]*k+[2,2]),
                   np.array([2,2]+[1]*(n-2)),
                   np.array([rng.choice((1,1,2,2,3,4)) for i in range(n)]),
                   np.array([rng.choice((1,2)) for i in range(n)])]
        tested = set()
        for w in weights:
            wt = tuple(map(int,w))
            if wt in tested:
                continue
            tested.add(wt)
            m = strongest(R,nz,w[:k])
            a,b = w[-2:]**2
            D = np.maximum.reduce((m[ix[:,0]],m[ix[:,1]]+a,
                                   m[ix[:,2]]+b,m[ix[:,3]]+a+b))
            Z = ((A0 @ w[:k])[ix[:,0]] + w[-2]*last[ix[:,1]]
                 + w[-1]*last[ix[:,2]])
            assert np.all(D>0)
            sq = Z*Z
            j = int(np.argmax(sq/D))
            # Thus even the maximization, not just the strict-hit test,
            # is certified by an integer comparison.
            assert np.all(sq*D[j] <= sq[j]*D)
            stats["gate-weight tests"] += len(ix)
            A = tuple(map(int,A0[ix[j,0]])) + (int(last[ix[j,1]]),int(last[ix[j,2]]))
            gain2 = Fraction(int(sq[j]), (1<<(2*n))*int(D[j]))
            if best is None or gain2 > best[0]:
                best = (gain2,[layers[i][0] for i in seq],
                        int(outcodes[j]),wt,A,int(D[j]))
            if gain2>1:
                hit = best
                break
            if len(tested) == 1:
                # Two additional profiles tailored to this prefix's best
                # uniform-weight readout; still test *all* its completions.
                hi = max(A)
                weights.extend(np.array([max(1,(s*x+hi//2)//hi) for x in A])
                               for s in (4,9))
        if hit or stats["eligible prefixes"] >= 1200:
            break
    print("n",n,"distinct prefix functions",len(seen_core),"counts",dict(stats),
          "best squared weighted ratio, layers after first two bits, terminal code,"
          " weights, singleton numerators over 2^n, maximum squared cost:",
          best, "strict hit",bool(hit), flush=True)
    if hit:
        break
```
