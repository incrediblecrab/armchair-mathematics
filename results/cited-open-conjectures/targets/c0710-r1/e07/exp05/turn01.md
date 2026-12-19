```python
from itertools import chain, combinations
from collections import Counter
from math import gcd, isqrt

def square(x):
    return x >= 0 and isqrt(x)**2 == x

def search(N, difference_sets):
    benchmark = [n for n in range(N) if square(1 + 24*n)]
    counts, anchor_hist, window_hist = Counter(), Counter(), Counter()
    best = None
    for ds in difference_sets:
        counts["difference_sets"] += 1
        i, j, k, s = ds
        radii = set()
        for a, b, c, d in ((i,j,k,s), (i,k,j,s), (i,s,j,k)):
            # Within each pair, negating both signs leaves its row unchanged.
            # The four row choices below therefore cover all 16 signings.
            for x, y in (((a+b)**2, (a-b)**2), ((a-b)**2, (a+b)**2)):
                for z, w in (((c+d)**2, (c-d)**2), ((c-d)**2, (c+d)**2)):
                    counts["signed_systems"] += 4
                    det, p, r = x*w-y*z, w-y, x-z
                    if det == 0:
                        assert (x,y) != (z,w)  # proportional but inconsistent
                        continue
                    if det < 0:
                        det, p, r = -det, -p, -r
                    if p <= 0 or r <= 0:
                        continue
                    counts["positive_AB_signed"] += 4
                    # A=p/det, B=r/det. Reduce U^2 before testing squareness.
                    num, den = det*(p+r), 4*p*r
                    if num <= s*s*den:
                        continue
                    g = gcd(num, den)
                    num, den = num//g, den//g
                    u, v = isqrt(num), isqrt(den)
                    if u*u == num and v*v == den:
                        counts["rational_U_gt_s_signed"] += 4
                        radii.add((u,v))
        counts["distinct_D_U"] += len(radii)
        anchors = sorted((s + sign*d)//2 for d in ds for sign in (-1,1))
        assert len(set(anchors)) == 8 and anchors[0] == 0 and anchors[-1] == s
        detail = []
        for u, v in sorted(radii):
            H, K = u-s*v, 2*v
            g = gcd(H,K)
            H, K = H//g, K//g
            a0, q = H*H, H*K
            h = sum(square(a0+n*q) for n in anchors)
            anchor_hist[h] += 1
            if N == 57:
                detail.append(((u,v),h))
            if h != 8:
                continue
            counts["octet_D_U"] += 1
            lo = s-N+1
            roots = {n:isqrt(a0+n*q) for n in range(lo,N) if square(a0+n*q)}
            for L in range(lo,1):
                hits = [(n-L,x) for n,x in roots.items() if L <= n < L+N]
                window_hist[len(hits)] += 1
                if best is None or len(hits) > best["count"]:
                    best = dict(count=len(hits), D=ds, U=(u,v), H=H, K=K,
                                L=L, N=N, q=q, a=a0+L*q, index_root=hits)
        if N == 57:
            print("D, [(reduced U, square anchors)]:", ds, detail)
    if best is not None:
        a, q = best["a"], best["q"]
        assert best["index_root"] == [(n,isqrt(a+n*q)) for n in range(N)
                                      if square(a+n*q)]
    print("N, benchmark indices, win threshold:", N, benchmark, len(benchmark)+1)
    print("counts:", dict(counts))
    print("square anchors per distinct (D,U):", sorted(anchor_hist.items()))
    print("hits per containing window of verified octets:", sorted(window_hist.items()))
    print("best verified octet window:", best, flush=True)

search(57, [(8,26,28,30), (14,38,40,52), (19,33,37,39)])
search(77, chain(combinations(range(1,77,2),4), combinations(range(2,77,2),4)))
```
