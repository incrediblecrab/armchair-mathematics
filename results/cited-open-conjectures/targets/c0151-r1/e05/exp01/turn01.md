```python
from itertools import combinations
import numpy as np
import sympy as sp

R = sp.Rational
x = sp.symbols("x")

def filters(B, w):
    n = int(sum(w))
    F = sp.Matrix((B * w[None, :]).tolist())
    d = R((F**2).trace(), n*n)
    t = R((F**3).trace(), n**3)
    h = d - R(4, 9)
    ok = h > 0 and (t >= d**3 or (d**3-t)**2 < h**3)
    return d, t, h, bool(ok)

def quotient(B, w, tri):
    masks = B[:, list(tri)] @ np.array([1, 2, 4], dtype=np.int64)
    keys = sorted(set(masks))
    assert 7 not in keys
    C = (masks[:, None] == keys).astype(np.int64) * w[:, None]
    sizes = C.sum(axis=0)
    H = C.T @ B @ C
    # Similar to nQ, with rational entries.
    L = sp.diag(*(R(1, int(s)) for s in sizes)) * sp.Matrix(H.tolist())
    return sizes.tolist(), L

def energy_interval(poly, positive=False, digits=5):
    lo = hi = 0
    for (a, b), mult in poly.intervals(eps=R(1, 10**digits)):
        if positive:
            lo += mult * max(a, 0)**2
            hi += mult * max(b, 0)**2
        else:
            lo += mult * min(b, 0)**2
            hi += mult * min(a, 0)**2
    return lo, hi

def test_kg(name, E, weights):
    w = np.array(weights, dtype=np.int64)
    B = np.array([[int(set(a).isdisjoint(b)) for b in E] for a in E],
                 dtype=np.int64)
    n = int(sum(w))
    d, t, h, ok = filters(B, w)
    tris = [z for z in combinations(range(len(E)), 3)
            if all(B[i,j] for i,j in combinations(z, 2))]
    passes = 0
    bestlo = besthi = -1
    besttri = None
    for z in tris:
        _, L = quotient(B, w, z)
        f = L.charpoly(x).as_poly()
        for k in (3, 6, 12):
            lo, hi = energy_interval(f, digits=k)
            if lo >= n*n*h or hi < n*n*h:
                break
        assert lo >= n*n*h or hi < n*n*h
        passes += int(bool(lo >= n*n*h))
        if lo > bestlo:
            bestlo, besttri = lo, tuple(E[i] for i in z)
        besthi = max(besthi, hi)
    print(name, "n,d,t,filters:", n, d, t, ok, "passing triangle types:",
          passes, "/", len(tris), "best lower-bound triangle:", besttri,
          "max s-(Q) in units of 1/10^5:",
          (sp.floor(10**5*bestlo/n**2), sp.ceiling(10**5*besthi/n**2)),
          "target:", h)
    if ok and not passes:
        f = sp.Matrix((B*w[None,:]).tolist()).charpoly(x).as_poly()
        print("Full nontrivial spectrum polynomial:", sp.factor(f.as_expr()),
              "additional zeros:", n-len(E), "s+ enclosure:", energy_interval(f, True))

E8 = [(0,1),(0,4),(1,2),(2,3),(2,5),(3,6),(4,5),(5,6)]
test_kg("eight-cell", E8, [4,4,5,1,2,8,5,1])
E = list(combinations(range(7), 2))
for heavy in [(12,12,12), (40,40,40), (60,48,36)]:
    weights = dict(zip([(0,1),(2,3),(4,5)], heavy))
    test_kg("matching-heavy "+str(heavy), E, [weights.get(e,1) for e in E])

# Dense K4-free core: K3 x K_l, adjacent iff both coordinates differ.
# Row and column permutations act transitively on its triangles.
for l in (6, 8, 10, 12, 16, 24, 40):
    n = 3*l
    V = [(i,j) for i in range(3) for j in range(l)]
    B = np.array([[int(i != k and j != h) for k,h in V] for i,j in V],
                 dtype=np.int64)
    w = np.ones(n, dtype=np.int64)
    d = R(2*(l-1), 3*l)
    t = R(2*(l-1)*(l-2), 9*l*l)
    target = n*n*(d-R(4,9))
    gap = (d-R(4,9))**3 - (d**3-t)**2
    sizes, L = quotient(B, w, (0,l+1,2*l+2))
    f = L.charpoly(x).as_poly()
    lo, hi = energy_interval(f)
    print("product l =", l, "filters:", bool(target>0 and gap>0),
          "n^2 s-(Q) in", (sp.floor(100*lo)/100,sp.ceiling(100*hi)/100),
          "vs", target)
    if target>0 and gap>0 and hi<target:
        print("CERTIFICATE:", "l,n,d,t,filter gap:", l,n,d,t,gap,
              "sizes:", sizes, "matrix nQ up to similarity:", L.tolist(),
              "charpoly:", sp.factor(f.as_expr()),
              "isolators:", f.intervals(eps=R(1,1000)),
              "full adjacency eigenvalues with multiplicities:",
              [(2*(l-1),1),(1,2*(l-1)), (-(l-1),2),(-2,l-1)],
              "s+:", 4*(l-1)**2+2*(l-1), "bound:", 4*l*l)
        break
```
