```python
from math import gcd, isqrt
from functools import lru_cache
from collections import defaultdict, Counter

N = 57
W = N - 1
M = 2 * W
limit = 2 * M * M
sf = [0] * (limit + 1)
sq = [0] * (limit + 1)
for h in range(1, limit + 1):
    if not sf[h]:
        for k in range(1, isqrt(limit // h) + 1):
            sf[h*k*k], sq[h*k*k] = h, k

@lru_cache(None)
def anchors(u, v):
    K = [u + 2*v*i for i in range(N)]
    masks = []
    best = None
    for j, k in enumerate(K):
        mask = 0
        if k > 0:
            for i, x in enumerate(K):
                y = k*x
                if y >= 0 and isqrt(y)**2 == y:
                    mask |= 1 << i
            score = (-mask.bit_count(), 2*v*k, abs(u*k), u*k, j)
            if best is None or score < best:
                best = score
        masks.append(mask)
    return masks, best

tags = ("literal", "mixed-sign", "repeated-middle-index")
seen = {t: set() for t in tags}
confirmed = {t: set() for t in tags}
counts = Counter()
best = {}

def record(tag, kind, score, u, v, j, m, n, s1, d1, e1, s2, d2, e2, mask):
    key = tag, kind
    if key not in best or score < best[key][0]:
        best[key] = (score, (u, v, j), (m, n), (s1,d1,e1,s2,d2,e2),
                     [i for i in range(N) if mask >> i & 1])

# With c=m/n reduced and t_i=z+s_i, t_i^2 has numerator divisible
# by n and denominator coprime to n before cancellation. For p^b||n
# this gives v_p(t_i)>=ceil(b/2), hence n | (t_1-t_2)^2 = Delta^2.
# Enumerate n=h*k^2, h squarefree, by r=h*k, which must divide Delta.
for r in range(1, M + 1):
    for k in range(1, r + 1):
        if r % k or sf[r//k] != r//k:
            continue
        n = r*k
        for m in range(0 if n == 1 else 1, n):
            if gcd(m,n) != 1:
                continue
            # m>=0 suffices: simultaneously negating both e's negates c.
            # H=(d+e)/2, L=(d-e)/2. An odd prime in sf(n+m) must
            # divide H, by reducing (n^2-m^2)*t_i^2 at that prime;
            # likewise the odd part of sf(n-m) divides L.
            p, b = n+m, n-m
            hp, hb = sf[p], sf[b]
            hs, ls = hp//gcd(hp,2), hb//gcd(hb,2)
            dmax = min(W, M-r-hs-ls)
            if hs + ls > dmax:
                continue
            g = gcd(hp,hb)
            rad = (hp//g)*(hb//g)
            den = sq[p]*sq[b]*g
            assert rad*den**2 == n*n-m*m
            table = defaultdict(list)
            for H in range(hs, dmax+1-ls, hs):
                for L in range(ls, dmax+1-H, ls):
                    X = 2*n*(b*H*H + p*L*L)
                    if X % rad:
                        continue
                    w = isqrt(X//rad)
                    if w*w*rad == X:
                        shape = (H+L, H-L)
                        table[w].append(shape)
                        table[-w].append(shape)

            for w1, shapes1 in table.items():
                for delta in range(r, M+1, r):
                    w2 = w1 - delta*den
                    shapes2 = table.get(w2)
                    if not shapes2:
                        continue
                    gg = gcd(w2, den)
                    v = den//gg
                    for d1,e1 in shapes1:
                        for d2,e2 in shapes2:
                            if (d1-d2-delta) % 2:
                                continue
                            lo = max(d2, d1-delta)
                            hi = min(M-d2, M-d1-delta)
                            if lo > hi:
                                continue
                            tag = (tags[2] if not e1 or not e2 else
                                   tags[0] if not m or e1*e2 > 0 else tags[1])
                            for s2 in range(lo, hi+1, 2):
                                s1 = s2+delta
                                u = w2//gg - v*s2
                                slope = u,v
                                masks, rawbest = anchors(u,v)
                                counts[tag,"placements"] += 1
                                if slope not in seen[tag]:
                                    seen[tag].add(slope)
                                    if rawbest is not None:
                                        j = rawbest[-1]
                                        record(tag,"all anchors",rawbest,u,v,j,m,n,
                                               s1,d1,e1,s2,d2,e2,masks[j])
                                inds = ((s1-d1)//2, (s1+d1)//2, (s1-e1)//2,
                                        (s1+e1)//2, (s2-d2)//2, (s2+d2)//2,
                                        (s2-e2)//2, (s2+e2)//2)
                                last = max(inds)
                                mask = masks[last]
                                if mask and all(mask >> i & 1 for i in inds):
                                    counts[tag,"verified placements"] += 1
                                    if slope in confirmed[tag]:
                                        # One slope can support different anchor classes.
                                        pass
                                    confirmed[tag].add(slope)
                                    j = next(i for i in range(N)
                                             if masks[i] == mask)
                                    K = u+2*v*j
                                    score = (-mask.bit_count(),2*v*K,abs(u*K),u*K,j)
                                    record(tag,"both quartets hit",score,u,v,j,m,n,
                                           s1,d1,e1,s2,d2,e2,mask)

print("benchmark", [i for i in range(N) if isqrt(1+24*i)**2 == 1+24*i])
print("union slopes:", len(set.union(*seen.values())),
      "union nondegenerate:",len(seen[tags[0]] | seen[tags[1]]),
      "confirmed nondegenerate:",len(confirmed[tags[0]] | confirmed[tags[1]]))
for t in tags:
    print(t, "placements", counts[t,"placements"], "slopes", len(seen[t]),
          "verified placements", counts[t,"verified placements"],
          "verified slopes", len(confirmed[t]))
    for kind in ("all anchors","both quartets hit"):
        print(kind, "((-count,q,abs(a),a,j),(u,v,j),(m,n),(s1,d1,e1,s2,d2,e2),hits)",
              best.get((t,kind)))
```
