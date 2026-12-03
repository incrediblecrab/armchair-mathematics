```python
from itertools import combinations, product
from collections import Counter
import numpy as np

L = 11
A = np.array([[int(3 <= (i-j) % L <= 8) for j in range(L)]
              for i in range(L)], dtype=np.int64)
I = {0, 1}
F = range(2, L)
cross = np.array([[int((i in I) != (j in I)) for j in range(L)]
                  for i in range(L)], dtype=np.int64) * A
Q = 4*np.ones_like(A) - 6*A - 3*cross
# w'Qw = 4n² - 12m - 6e. Nonnegativity implies the outer arc
# test with b² <= 4(m-e)/3, since its squared slack is
# 4n²(w'Qw) + 81e².

# Rotate a minimum-weight consecutive pair to I. Scale its mass to 2.
# The resulting fractional vertex-cover polyhedron of C11 has recession
# rays e_i, i outside I. Its vertices are the all-ones vector and twice
# the minimal binary covers tight on I: tight adjacent-pair equalities
# alternate, pinned by a zero unless the entire odd cycle is tight.
V = [tuple([1]*L)]
for c in product(range(2), repeat=L):
    if c[0]+c[1] != 1 or any(c[i]+c[(i+1)%L] < 1 for i in range(L)):
        continue
    if all(not c[i] or not (c[(i-1)%L] and c[(i+1)%L]) for i in range(L)):
        V.append(tuple(2*a for a in c))
V = np.array(V, dtype=np.int64)
B = V @ Q
G = B @ V.T
print("cover vertices:", len(V), "minimum baseline Gram entry:", int(G.min()))

# Write w = v+u, where v is a convex combination of V and u >= 0
# is supported outside I. For fixed v and total u, shifting weight
# between nonadjacent positive coordinates of u is affine in the
# objective. Thus a minimizing u can be chosen supported on a clique.
tri = [t for t in combinations(F, 3) if all(A[i,j] for i,j in combinations(t,2))]
tri_min = min((int(s), t, r) for t in tri
              for r,s in enumerate(B[:,t].sum(axis=1)))
print("triangle recession coefficient minimum (value, triangle, cover):", tri_min)
# On a triangle Q_K 1 = 0. If the coefficient above is nonnegative,
# subtracting min(u_i) from its three coordinates cannot raise w'Qw.
# Hence only edge-supported residuals, including singletons, remain.

stats = Counter()
worst = None
for i,j in combinations(F,2):
    if not A[i,j]:
        continue
    K = [i,j]
    H = Q[np.ix_(K,K)]
    assert np.array_equal(H, [[4,-2],[-2,4]])
    X = []
    for a,b in B[:,K]:
        # x/12 minimizes z'Hz + 2(a,b)z on the nonnegative quadrant.
        opts = [(0,0), (-3*a,0), (0,-3*b), (-4*a-2*b,-2*a-4*b)]
        for x,y in opts:
            g,h = 12*a+4*x-2*y, 12*b-2*x+4*y
            if min(x,y,g,h) >= 0 and x*g+y*h == 0:
                X.append((x,y))
                break
        else:
            raise AssertionError((a,b))
    X = np.array(X)
    # Complete a square at the convex combination of the individual
    # minimizers. The omitted linear term in u is nonnegative by KKT.
    P = 144*G-X@H@X.T
    r,s = np.unravel_index(P.argmin(),P.shape)
    entry = (int(P[r,s]), i,j,int(r),int(s))
    if worst is None or entry < worst:
        worst = entry
    stats["residual edges"] += 1
    stats["negative diagonal"] += int(np.sum(np.diag(P)<0))
    stats["negative off diagonal"] += int(np.sum(np.triu(P,1)<0))
    stats["entrywise certified edges"] += int(P.min()>=0)
print("square certificates:", dict(stats), "worst scaled entry:", worst)
if worst[0] < 0:
    _,i,j,r,s = worst
    print("worst covers:", V[r].tolist(), V[s].tolist(),
          "baseline Gram:", int(G[r,s]), "linear terms:",
          B[r,[i,j]].tolist(), B[s,[i,j]].tolist())
```
