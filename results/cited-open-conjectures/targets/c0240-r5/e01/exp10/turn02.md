```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np

def scan(m, max_missing=9):
    n = 2*m
    full = (1 << n) - 1
    stride = n + 1
    digit = (1 << stride) - 1

    @lru_cache(None)
    def free_words(k):
        # Polynomial for k-runs ending in an unconstrained word, initially reset.
        r = [1] + [0]*k
        out = [1]
        for _ in range(m):
            r = [sum(r)] + r[:k-1] + [(r[k-1] + r[k]) << stride]
            out.append(sum(r))
        return out

    @lru_cache(None)
    def half(k, w):
        # L[s][t]: polynomial for a half with exactly s terminal ones,
        # preceded across the seam by t ones; score only its first w ends.
        L = [[0]*(m+1) for _ in range(m+1)]
        for s in range(m+1):
            if s == m:
                for t in range(m+1):
                    L[s][t] = 1 << (stride*max(0, w-max(0,k-t-1)))
                continue
            suffix_score = max(0, w-(m-s)-k+1)
            for p in range(m-s):  # exact initial ones before the first zero
                h = max(0, m-p-s-2)  # free middle between first and last zeros
                r = min(h, max(0, w-p-1))
                mid = free_words(k)[r] << (h-r + stride*suffix_score)
                for t in range(m+1):
                    prefix_score = max(0, min(w,p)-max(0,k-t-1))
                    L[s][t] += mid << (stride*prefix_score)
        return L

    def interval(k, i):
        return sum(1 << ((i-j) % n) for j in range(k))

    def ends(z, k):
        length = 1
        while length < k:
            h = min(length, k-length)
            z = z & (((z << h) & np.uint64(full)) | (z >> (n-h)))
            length += h
        return z

    best = None
    tested = ties1 = ties_wide = strict = 0
    by_width = {}
    for b in range(3,m):
        for a in range(2,b):
            d = n-a-b
            if d > max_missing:
                continue
            # Inclusion-exclusion over *all* translates. Each event means that
            # the holes of both sets lie inside the complement of that translate.
            c = Counter()
            for i in range(n):
                D = full ^ (interval(a,i) | interval(b,i+m))
                delta = Counter({D: 1})
                for F, v in c.items():
                    delta[F & D] -= v
                c.update(delta)
                c = Counter({F:v for F,v in c.items() if v})

            holes, row, idx = {}, [], []
            for j, F in enumerate(c):
                R = F
                while True:
                    row.append(j)
                    idx.append(holes.setdefault(R, len(holes)))
                    if R == 0:
                        break
                    R = (R-1) & F
            row = np.asarray(row, dtype=np.int32)
            idx = np.asarray(idx, dtype=np.int32)
            weights = np.array(list(c.values()), dtype=np.int64)
            assert sum(abs(v)*4**F.bit_count() for F,v in c.items()) < 2**63
            total_good = sum(v*4**F.bit_count() for F,v in c.items())
            S = np.uint64(full) ^ np.array(list(holes), dtype=np.uint64)
            left, right = ends(S,a), ends(S,b) >> m
            score = np.zeros(len(S), dtype=np.int32)
            star = 1 << d

            for w in range(1,m+1):
                D = 2*w+1
                score += ((left & 1) + (right & 1)).astype(np.int32)
                left >>= 1
                right >>= 1
                Z = np.bincount(D*row + score[idx], minlength=D*len(c)).reshape(-1,D)
                good = Z.T @ (weights[:,None]*Z)
                assert np.all(good >= 0) and int(good.sum()) == total_good

                A, C = half(a,w), half(b,w)
                packed = sum(A[s][t]*C[t][s] for s in range(m+1) for t in range(m+1))
                P = np.array([(packed >> (stride*j)) & digit for j in range(D)], dtype=object)
                assert sum(P) == 1 << n and packed >> (stride*D) == 0
                H = np.outer(P,P) - good
                assert np.all(H >= 0) and np.array_equal(H,H.T)
                j,k = np.nonzero(H)
                q = 1 + int(np.minimum(j,k).max())
                tail = sum(P[q:])
                ratio = Fraction(tail,star)
                params = (m,a,b,w,q)
                rec = (ratio,params,tail,star)
                if (m,a,b,w) == (4,2,3,3):
                    assert P.tolist() == [98,78,45,24,8,2,1]
                    assert H[4:,4:].tolist() == [[32,5,0],[5,0,0],[0,0,0]]
                tested += 1
                if w == 1:
                    assert q == 2 and tail == star
                    ties1 += 1
                else:
                    ties_wide += (tail == star)
                    if best is None or ratio > best[0]:
                        best = rec
                    if w not in by_width or ratio > by_width[w]:
                        by_width[w] = ratio
                if tail > star:
                    strict += 1
                    print("EXCESS", rec, "P", P.tolist(),
                          "H upper corner", H[q-1:,q-1:].tolist(), flush=True)
    print("m",m,"omissions <=",max_missing,"tested",tested,"canonical ties",ties1,
          "wider ties",ties_wide,"excess",strict,"best wider",best,
          "width maxima",[(w,str(by_width[w])) for w in (2,3,4,5,m) if w in by_width],
          flush=True)
    half.cache_clear()
    free_words.cache_clear()

for m in (4,9,10,12,16,20,24,32):
    scan(m)
```
