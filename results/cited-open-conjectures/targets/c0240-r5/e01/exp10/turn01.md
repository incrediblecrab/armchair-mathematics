```python
import numpy as np
from fractions import Fraction

def run_lengths(bits, m, b):
    # The last b columns determine the capped terminal counters, even for
    # an all-ones track. Swap them to initialize the cyclic scan.
    def step(r, bit):
        return np.minimum(r + 1, b) * bit

    r = np.zeros_like(bits[:, 0])
    for i in range(m - b, m):
        r = step(r, bits[:, i])
    initial = r[::-1].copy()
    r = initial.copy()
    runs = np.empty_like(bits)
    for i in range(m):
        r = step(r, bits[:, i])
        runs[:, i] = r
    assert np.array_equal(r, initial[::-1])
    return runs

def bad_pair_polynomial(score, w, mask, mobius, nz):
    # bad(S & T) = sum_{U subset S,T} mobius[U]. Thus, if A_U counts
    # supersets of U by score, H(x,y) = sum_U mobius[U] A_U(x) A_U(y).
    d = 2*w + 1
    A = np.zeros((len(mask), d), dtype=np.int32)
    A[mask, score] = 1
    stride = 1
    while stride < len(mask):
        v = A.reshape(-1, 2, stride, d)
        v[:, 0] += v[:, 1]
        stride *= 2
    P = A[0].copy()
    Z = A[nz].astype(np.int64)
    H = Z.T @ (mobius[nz, None] * Z)
    return P, H

best_by_w = {}
best_detail = None
for m in range(4, 10):
    n = 2*m
    N = 1 << n
    mask = np.arange(N, dtype=np.int32)
    bits = np.array([[(mask >> (h*m+i)) & 1 for i in range(m)]
                     for h in range(2)], dtype=np.uint8)
    pop = np.fromiter((i.bit_count() for i in range(N)), np.uint8, count=N)
    # There are 3^(n-|U|) ordered pairs with intersection exactly U.
    multiplicity = np.array([3**(n-k) for k in range(n+1)], dtype=np.int64)[pop]
    tested = star_ties = excesses = 0
    wider_ties = []
    m_best = None
    for b in range(3, m):
        left, right = run_lengths(bits, m, b)
        for a in range(2, b):
            # Test every translate in both orientations, not just scored ones.
            bad = ~np.any(((left >= a) & (right >= b)) |
                          ((left >= b) & (right >= a)), axis=0)
            expected_H_sum = int(multiplicity[bad].sum())
            mobius = bad.astype(np.int32)
            for i in range(n):
                s = 1 << i
                v = mobius.reshape(-1, 2*s)
                v[:, s:] -= v[:, :s]
            nz = np.flatnonzero(mobius)
            score = np.zeros(N, dtype=np.uint8)
            star = 1 << (n-a-b)
            for w in range(1, m+1):
                score += (left[w-1] >= a)
                score += (right[w-1] >= b)
                P, H = bad_pair_polynomial(score, w, mask, mobius, nz)
                assert P.sum() == N and np.all(H >= 0)
                assert np.array_equal(H, H.T) and H.sum() == expected_H_sum
                if m == 4:
                    # Independent check from the interval definition and all ordered pairs.
                    def interval(k, end):
                        return sum(1 << ((end-i) % n) for i in range(k))
                    B = [interval(a,i) | interval(b,i+m) for i in range(n)]
                    inter = mask[:, None] & mask[None, :]
                    bad_direct = np.ones(inter.shape, dtype=bool)
                    for t in B:
                        bad_direct &= (inter & t) != t
                    direct_score = sum(((mask & t) == t).astype(np.int32)
                                       for i in range(w)
                                       for t in (interval(a,i), interval(b,i+m)))
                    assert np.array_equal(direct_score, score)
                    D = 2*w + 1
                    h = np.bincount((D*direct_score[:,None] +
                                     direct_score[None,:])[bad_direct], minlength=D*D)
                    assert np.array_equal(h.reshape(D,D), H)

                j, k = np.nonzero(H)
                q = 1 + int(np.minimum(j,k).max())
                tail = int(P[q:].sum())
                ratio = Fraction(tail, star)
                params = (m,a,b,w,q)
                tested += 1
                if w == 1:
                    assert q == 2 and tail == star
                    star_ties += 1
                elif tail == star:
                    wider_ties.append(params)
                if tail > star:
                    excesses += 1
                    print("COUNTEREXAMPLE (m,a,b,w,q)", params, "P", P.tolist(),
                          "tail", tail, "star", star, "H", H.tolist(), flush=True)
                if w > 1 and (m_best is None or ratio > m_best[0]):
                    m_best = (ratio, params, tail, star)
                if w not in best_by_w or ratio > best_by_w[w][0]:
                    best_by_w[w] = (ratio, params, tail, star)
                if w > 1 and (best_detail is None or ratio > best_detail[0]):
                    best_detail = (ratio, params, P.tolist(), H[q-1:,q-1:].tolist())
                if (m,a,b,w) == (4,2,3,3):
                    print("small certificate", params, "P", P.tolist(),
                          "H", H.tolist(), "tail", tail, "star", star, flush=True)
    print("m", m, "tested", tested, "w=1 ties", star_ties,
          "w>1 ties", len(wider_ties), wider_ties[:5], "excesses", excesses,
          "best w>1 (ratio,params,tail,star)", m_best, flush=True)

print("Best by window width (ratio to star, (m,a,b,w,q), tail, star):")
for w, rec in sorted(best_by_w.items()):
    print(w, rec)
print("Best w>1 certificate (ratio, params, P, H[q-1:,q-1:]):", best_detail)
```
