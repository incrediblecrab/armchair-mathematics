```python
from itertools import combinations
from math import gcd, isqrt, comb
from collections import Counter

def square(n):
    return n >= 0 and isqrt(n)**2 == n

benchmark = tuple(i for i in range(57) if square(1 + 24*i))
print("benchmark N=57:", benchmark, "next term:", 1 + 24*57)

counts, scores, by_k = Counter(), Counter(), Counter()
near, wins = [], []
best = -1
best_cert = None
best_fine = (-1, None)
for W in range(4, 33):
    for middle in combinations(range(1, W), 3):
        F = middle + (W,)
        if gcd(*F) != 1:
            continue
        counts["primitive_templates"] += 1
        C = gcd(*(e*f*(f-e) for e, f in combinations(F, 2)))
        H = 18*C // W
        if H <= W:
            continue
        counts["templates_passing_initial_bound"] += 1
        found = False
        for v in range(1, (H-1)//W + 1):
            for u in range(1, H-v*W + 1):
                if gcd(u, v) != 1:
                    continue
                counts["coprime_pairs_within_bound"] += 1
                g = gcd(*(e*(u+v*e) for e in F))
                assert C % g == 0 and gcd(g, v) == 1
                G = 4*v*g
                S, rem = divmod(W*(u+v*W), g)
                assert rem == 0
                if S > 18:
                    continue
                found = True
                counts["images_span_le_18"] += 1
                if F == (5, 9, 14, 15):
                    near.append((S, u, v, C, g))
                for k in range(1, 18//S + 1):
                    by_k[k] += 1
                    A, D, end = (k*u)**2, k*G, k*S
                    lo = end - 56
                    hits = tuple(j for j in range(lo, 57) if square(A+j*D))
                    assert all(k*e*(u+v*e)//g in hits for e in (0,)+F)
                    for start in range(lo, 1):
                        ix = tuple(j-start for j in hits if start <= j <= start+56)
                        m = len(ix)
                        scores[m] += 1
                        cert = (D, A+start*D, ix, (0,)+F, u, v, k, start)
                        if m > best or (m == best and cert < best_cert):
                            best, best_cert = m, cert
                        if k > 1 and (m > best_fine[0] or
                                      (m == best_fine[0] and cert < best_fine[1])):
                            best_fine = (m, cert)
                        if m > len(benchmark):
                            wins.append(cert)
        counts["templates_with_images"] += int(found)

print("counts:", dict(counts))
print("image/step pairs by k:", sorted(by_k.items()))
print("57-term windows by exact square count:", sorted(scores.items()))
print("certificate format: (q,a,hit_indices,E,u,v,k,start)")
print("best:", best, best_cert)
print("best at k>1:", best_fine)
print("near-miss images (S,u,v,C,g):", sorted(near))
print("wins:", len(wins), "first:", min(wins, default=None))
```
