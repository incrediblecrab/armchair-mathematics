```python
from math import gcd, isqrt
from collections import Counter

def square(x):
    return x >= 0 and isqrt(x)**2 == x

def search(N):
    benchmark = [n for n in range(N) if square(1 + 24*n)]
    triples, hist, best, bounds = Counter(), {}, {}, {}
    for k in range(3, N):
        for j in range(2, k):
            for i in range(1, min(j, k-j)):
                u, v = k*k - (j-i)**2, 2*(k-i-j)
                g = gcd(u, v)
                U, V = u//g, v//g
                if U < k*V:
                    continue
                q, a0 = 4*U*V, (U-k*V)**2
                roots = (U-k*V, U-(j-i)*V, U+(j-i)*V, U+k*V)
                assert all(a0+t*q == r*r for t, r in zip((0,i,j,k), roots))
                assert roots[0] + roots[3] == roots[1] + roots[2]
                # Separate the zero-root boundary and translates/scalings of 1+24n.
                branch = "positive" if U > k*V else "zero-boundary"
                lattice = ("benchmark-lattice" if square(24*q)
                           and (24*a0-q) % (24*q) == 0 else "other")
                group = branch, lattice
                triples[group] += 1
                H = hist.setdefault(group, Counter())
                prev = bounds.get(branch, (0, 0, 0))
                bounds[branch] = tuple(map(max, prev, (U, V, q)))

                lo = k-N+1
                prefix = [0]
                for t in range(lo, N):
                    prefix.append(prefix[-1] + square(a0+t*q))
                for s in range(lo, 1):
                    hits = prefix[s-lo+N] - prefix[s-lo]
                    H[hits] += 1
                    a = a0+s*q
                    key = (-hits, q, abs(a), a, i, j, k, s)
                    if group not in best or key < best[group]:
                        best[group] = key

    print("N =", N, "benchmark count =", len(benchmark), "indices =", benchmark)
    print("componentwise maxima (U,V,q'):", bounds)
    for group in sorted(hist):
        H = hist[group]
        neg_hits, q, _, a, i, j, k, s = best[group]
        indices = [n for n in range(N) if square(a+n*q)]
        assert len(indices) == -neg_hits == max(H)
        print(group, "triples =", triples[group], "anchored windows =", H.total(),
              "hit histogram =", sorted(H.items()))
        print("  best witness (a,q) =", (a,q), "anchor (i,j,k,s) =", (i,j,k,s),
              "hit indices =", indices, "roots =", [isqrt(a+n*q) for n in indices])
    print("winning anchored windows =",
          sum(count for H in hist.values() for h, count in H.items() if h > len(benchmark)))

for N in (70, 57):
    search(N)
```
