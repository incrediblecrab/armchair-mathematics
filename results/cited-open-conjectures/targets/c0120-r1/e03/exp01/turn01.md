```python
from fractions import Fraction
from itertools import product
from collections import Counter
import numpy as np

def ear_table(p):
    G = np.ones((1, 1, 1), dtype=object)
    for i, power in enumerate(p):
        j = (i + 1) % 3
        for _ in range(power):
            shape = G.shape
            H = np.zeros(tuple(n + int(r in (i, j)) for r, n in enumerate(shape)), dtype=object)
            for inc in ((), (j,), (i, j)):
                dst = tuple(slice(int(r in inc), n + int(r in inc)) for r, n in enumerate(shape))
                H[dst] += G
            G = H
    assert G.sum() == 3**sum(p)
    return G

def scan(m, h):
    p = (m, m, m+h)
    s = tuple(p[i]+p[i-1] for i in range(3))
    G = ear_table(p)
    assert G.shape == tuple(t+1 for t in s)
    stats = Counter()
    best_g = best_full = gap_example = None
    for j in range(3):
        other = [i for i in range(3) if i != j]
        D = np.moveaxis(G, j, -1)
        for fixed in np.ndindex(D.shape[:-1]):
            row = D[fixed].tolist()
            nz = [q for q, x in enumerate(row) if x]
            if not nz:
                continue
            stats["g_nonzero_lines"] += 1
            if len(nz) != nz[-1]-nz[0]+1:
                stats["g_lines_with_holes"] += 1
                if gap_example is None:
                    gap_example = (m,h,j,fixed,nz)

            t1, t2 = (s[i]-v for i,v in zip(other,fixed))
            can_lift = min(t1,t2) >= 2
            if can_lift:
                # For each of the two fixed-height binomials, the weakest
                # positive-neighbor ratio occurs at the middle lower index.
                b1,b2 = t1//2,t2//2
                mult_n = (b1+1)*(t1-b1+1)*(b2+1)*(t2-b2+1)
                mult_d = b1*(t1-b1)*b2*(t2-b2)
            for q in range(nz[0]+1, nz[-1]):
                L,C,R = row[q-1:q+2]
                if not L or not R:
                    continue
                n,d = C*C,L*R
                stats["g_positive_neighbor_tests"] += 1
                stats["g_failures"] += int(n<d)
                stats["g_equalities"] += int(n==d)
                if best_g is None or n*best_g[1] < d*best_g[0]:
                    best_g = (n,d,(m,h,j,fixed,q))
                if not can_lift:
                    continue
                tj = s[j]-q
                assert tj >= 1
                # Common lower indices at the center: 0..tj-1 for i=j,
                # 1..ti-1 for i!=j. Independent choices are distinct fixed k.
                stats["full_positive_neighbor_tests"] += tj*(t1-1)*(t2-1)
                # For i=j, the upper index varies, and lower index 0
                # gives ratio 1, the minimum.
                N,den = n*mult_n,d*mult_d
                stats["liftable_centers_with_failure"] += int(N<den)
                stats["liftable_centers_with_equality_at_min"] += int(N==den)
                if best_full is None or N*best_full[1] < den*best_full[0]:
                    e,b = [0]*3,[0]*3
                    e[j] = q
                    for i,v,bi in zip(other,fixed,(b1,b2)):
                        e[i],b[i] = v,bi
                    k = tuple(b[i]+p[i]+e[i-1]-e[(i+1)%3] for i in range(3))
                    best_full = (N,den,(m,h,j,tuple(e),k))
    return stats, (Fraction(*best_g[:2]),best_g[2]), (Fraction(*best_full[:2]),best_full[2]), gap_example

tot = Counter()
records = []
for m,h in product(range(2,17),(0,1,3)):
    counts, bg, bf, gap = scan(m,h)
    tot.update(counts)
    records.append((m,h,bg,bf))
    if gap:
        print("GAP",gap)
    if bf[0] <= 1:
        print("FULL MIN <= 1",bf)
print("TOTAL",dict(tot))
for m in (2,4,8,12,16):
    print("m",m,"(h, min g ratio, min full ear ratio)",
          [(h,str(g[0]),str(f[0])) for mm,h,g,f in records if mm==m])
print("GLOBAL G MIN",min(r[2] for r in records))
print("GLOBAL FULL EAR MIN",min(r[3] for r in records))
```
