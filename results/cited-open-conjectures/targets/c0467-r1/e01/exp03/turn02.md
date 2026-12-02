```python
from itertools import combinations_with_replacement, product
from functools import cache
from math import comb
from collections import Counter

G = tuple(g for g in range(32) if g.bit_count() % 2 == 0)
S = (1, 2, 4, 8, 15)
reps = []
for a in combinations_with_replacement(range(3), 5):
    reps.append(a)
    if 0 not in a:
        reps.append((-a[0], *a[1:]))

# Identity traces and obstruction scores from the preceding exact graded count.
Ds = (3328,3328,3840,3328,4032,5376,3328,4608,6528,9472,3584,5504,8704,
      14144,23552,3328,3840,6912,7424,13312,14336,26624,27648,53248,
      53248,106496,106496)
scores = (-1068,-1068,-1224,-1068,-1284,-1716,-1068,-1480,-2092,-3024,
          -1164,-1788,-2836,-4644,-7836,-1068,-1260,-2280,-2472,-4476,
          -4860,-9168,-9552,-18732,-18732,-38136,-38136)

@cache
def fixed_trace(a):
    # A nonidentity mask projects each orbit to all corners of its box.
    # x belongs to k times their convex hull iff there is a real 0 <= u <= k
    # with |x_i| <= k + u*(a_i-1) simultaneously for every i.
    f = len(a)
    N = []
    for k in range(f+1):
        count = 0
        for x in product(*(range(k*max(1,v)+1) for v in a)):
            lo, hi = 0, k
            for y, v in zip(x,a):
                if v == 0:
                    hi = min(hi, k-y)
                elif v == 1 and y > k:
                    hi = -1
                elif v == 2:
                    lo = max(lo, y-k)
            if lo <= hi:
                count += 1 << sum(y > 0 for y in x)
        N.append(count)
    # The projected polytope is integral in the ambient fixed lattice.
    # Its normalized volume is the f-th forward difference of N at zero.
    vol = sum((-1)**(f-j)*comb(f,j)*n for j,n in enumerate(N))
    return (1 << (5-f))*vol

regular_counts = []
for w,D,old_score in zip(reps,Ds,scores,strict=True):
    T = {0:D}
    for g in G[1:]:
        a = tuple(sorted(abs(w[i]) for i in range(5) if not (g >> i) & 1))
        T[g] = fixed_trace(a)
    walsh_sums = [sum((-1)**((a & g).bit_count()) * T[g] for g in G)
                  for a in range(16)]
    assert all(v % 16 == 0 for v in walsh_sums)
    assert 2*sum(walsh_sums[a]//16 for a in S)-D == old_score

    # G/<g> has eight points, and only e and g fix any of them.
    orbit8 = {}
    for g in G[1:]:
        n,r = divmod(T[g],8)
        assert r == 0 and n >= 0
        orbit8[g] = n
    nreg,r = divmod(D-8*sum(orbit8.values()),16)
    if r or nreg < 0:
        print("No decomposition using just stabilizers of order <=2:", w,D,T)
        continue
    rebuilt = {g: 16*nreg*(g==0) +
               sum(8*n for h,n in orbit8.items() if g==0 or g==h)
               for g in G}
    assert rebuilt == T
    regular_counts.append(nreg)
    print(w, "regular orbits:", nreg,
          "size-8 orbit multiplicities (multiplicity:number of masks):",
          dict(sorted(Counter(orbit8.values()).items())))

print("Exact permutation certificates:", len(regular_counts), "of", len(reps),
      "; range of regular-orbit counts:", (min(regular_counts),max(regular_counts)))
```
