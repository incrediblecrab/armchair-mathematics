```python
import itertools as it
import numpy as np

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail

caps = [tuple(8 - d for d in ds) for ds in compositions(6, 7)]
blocks = list(compositions(2, 7))
assert len(caps) == 924 and len(blocks) == 28
ALL = (1 << len(caps)) - 1

# Bit d records whether this many residual copies fit deficit assignment d.
F = [[sum(1 << d for d, cap in enumerate(caps) if c <= cap[i])
      for c in range(9)] for i in range(7)]
F012 = np.array([F[0][x] & F[1][y] & F[2][z]
                 for x, y, z in it.product(range(9), repeat=3)], dtype=object)
F3456 = np.array([F[3][w] & F[4][x] & F[5][y] & F[6][z]
                  for w, x, y, z in it.product(range(9), repeat=4)], dtype=object)

I = np.arange(81, dtype=np.int16)
a, b = I // 9, I % 9
E = (a[:, None] * a + b[:, None] * b) % 9
frame = [(0, 0, 0, 0)] + [tuple(int(i == j) for i in range(4)) for j in range(4)]

def points(row):
    return frame + [tuple((-(int(t) // 9)) % 9 for t in row[1:]),
                    tuple((-int(t)) % 9 for t in row[1:])]

def indexed_dp(P, mult):
    dp = np.zeros((37, 9, 9, 9, 9), dtype=object)
    dp[0, 0, 0, 0, 0] = 1
    used = 0
    for p, n in zip(P, mult):
        for _ in range(n):
            hi = min(36, used + 1)
            dp[1:hi+1] += np.roll(dp[:hi], shift=p, axis=(1, 2, 3, 4))
            used += 1
    return int(dp[36, 0, 0, 0, 0])

hist = [0, 0, 0, 0]
nrep = nlabel = 0
hard = None

# Each frame point has a row (x,y) of NEGATIVE barycentric coordinates
# of u,v, encoded as 9*x+y. Both column sums are 8 modulo 9. Sorting
# these five rows uses only permutations of the affine frame; u,v stay ordered.
for first in range(81):
    mid = np.array(list(it.combinations_with_replacement(range(first, 81), 3)),
                   dtype=np.int16)
    last = (9 * ((8 - first // 9 - (mid // 9).sum(1)) % 9)
            + ((8 - first % 9 - (mid % 9).sum(1)) % 9))
    ok = last >= mid[:, 2]
    R = np.column_stack((np.full(int(ok.sum()), first), mid[ok], last[ok])).astype(np.int16)
    x, y = R // 9, R % 9
    # A frame point has negative barycentric column a permutation of (8,0,0,0,0).
    R = R[(x != y).any(1)
          & ~(((x == 0).sum(1) == 4) & ((x == 8).sum(1) == 1))
          & ~(((y == 0).sum(1) == 4) & ((y == 8).sum(1) == 1))]

    for start in range(0, len(R), 512):
        r = R[start:start+512]
        run = np.ones(len(r), dtype=np.int64)
        denom = run.copy()
        for i in range(1, 5):
            run = np.where(r[:, i] == r[:, i-1], run + 1, 1)
            denom *= run
        weight = 120 // denom
        nrep += len(r)
        nlabel += int(weight.sum())

        c = [E[r[:, i]] for i in range(5)]
        L = sum(c) + a + b
        assert np.all(L % 9 == 0)
        fit = (F012[81*c[0] + 9*c[1] + c[2]]
               & F3456[(9*c[3] + c[4])*81 + I])
        seen = np.zeros(len(r), dtype=object)
        for j, length in enumerate((36, 27, 18)):
            layer = np.bitwise_or.reduce(fit, axis=1, where=(L == length), initial=0)
            fresh = layer & (ALL ^ seen)
            counts = np.fromiter((int(m).bit_count() for m in fresh), dtype=np.int64)
            hist[j] += int(weight @ counts)
            if length == 18 and hard is None and np.any(counts):
                s = int(np.flatnonzero(counts)[0])
                m = int(fresh[s])
                d = (m & -m).bit_length() - 1
                t = next(t for t in range(81)
                         if L[s, t] == 18 and ((int(fit[s, t]) >> d) & 1))
                mult = list(caps[d])
                take = [int(ci[s, t]) for ci in c] + [int(a[t]), int(b[t])]
                mult[0] += 18
                take[0] += 18
                P = points(r[s])
                assert sum(take) == 36 and all(v <= n for v, n in zip(take, mult))
                assert all(sum(v*p[i] for v, p in zip(take, P)) % 9 == 0 for i in range(4))
                hard = (P, mult, take)
            seen |= layer
            if np.all(seen == ALL):
                break

        # Only residual misses need the unrestricted block-borrowing criterion.
        for s in np.flatnonzero(seen != ALL):
            missing = ALL ^ int(seen[s])
            hist[3] += int(weight[s]) * missing.bit_count()
            C = np.column_stack([ci[s] for ci in c] + [a, b])
            while missing:
                bit = missing & -missing
                missing ^= bit
                cap = np.array(caps[bit.bit_length()-1])
                for h in blocks:
                    mult = cap + 9*np.array(h)
                    spare = ((mult - C) // 9).sum(1)
                    if not np.any((C <= mult).all(1) & (L[s] <= 36) & (36 <= L[s] + 9*spare)):
                        P = points(r[s])
                        N = indexed_dp(P, mult)
                        assert N == 0
                        print("COUNTEREXAMPLE points, multiplicities, indexed N36:",
                              P, mult.tolist(), N, flush=True)
                        raise SystemExit
    if first in (0, 8, 24, 48, 80):
        print("Exhausted sorted first row through", first, "representatives", nrep,
              "ordered supports", nlabel, "histogram", hist, flush=True)

assert nlabel == (9**4 - 5) * (9**4 - 6)
assert sum(hist) == nlabel * len(caps)
print("Largest fitting residual length (36,27,18,none):", hist)
print("Ordered H=2 support/deficit/block assignments exhausted:", sum(hist)*len(blocks))
print("Assignments avoiding 36:", 0)
if hard is not None:
    P, mult, take = hard
    print("Example requiring both reserved blocks in the residual test:",
          "points", P, "multiplicities", mult, "selection", take,
          "indexed N36", indexed_dp(P, mult))
```
