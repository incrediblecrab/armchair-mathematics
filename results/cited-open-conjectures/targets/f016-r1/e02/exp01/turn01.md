```python
from itertools import product
from collections import Counter
from math import comb
import numpy as np
from scipy.spatial import ConvexHull, QhullError

# Each Eisenstein integer is the pair (a,b) representing a+b*omega.
O, U, V = (0, 0), (1, 0), (-1, 0)
def rot(z, k):
    for _ in range(k % 3):
        z = (-z[1], z[0] - z[1])
    return z

def act(v, a, b, c=0):  # S^a D^b Z^c
    return tuple(rot(v[(i-a) % 3], b*((i-a) % 3) + c) for i in range(3))

def orbit(v):
    return sorted({act(v, a, b, c) for a,b,c in product(range(3), repeat=3)})

bottom = orbit((U, O, O))
directions = [(0,1), (1,0), (1,1), (1,2)]
chars = list(product(range(3), repeat=2))
def sigma(v):
    return sum(a+b for a,b in v)

# The bottom differences generate ker(sigma mod 3): in the quotient
# all coordinate units e_i and omega*e_i equal e_1, and 3e_1=0.
# Top differences lie in this kernel. At height h and dilation m the
# required congruence is sigma(x) = m + (sigma(w)-1)*h mod 3.
def cone_rows(w, top):
    rows = []
    for h, layer in enumerate((bottom, top)):
        for v in layer:
            u = [x for z in v for x in z]
            s = sum(u) - 1 - (sigma(w)-1)*h
            assert s % 3 == 0
            # Replacing u[0] by s/3 identifies the homogeneous lattice
            # with Z^8; inverse uses the other five coordinates, h and m.
            rows.append([s//3] + u[1:] + [h,1])
    return np.array(rows, dtype=np.int64)

def triangulate(B):
    # Floating hull only proposes simplices. Verify strict lower supports
    # and that every unpaired ridge is on an exact support of the input.
    rng = np.random.default_rng(814031)
    for trial in range(8):
        lift = rng.integers(0, 1000001, size=len(B))
        try:
            hull = ConvexHull(np.column_stack((B[:,:-1], lift/1000000.)))
        except QhullError:
            continue
        ix = np.sort(hull.simplices[hull.equations[:,-2] < -1e-8], axis=1)
        ix = np.unique(ix, axis=0)
        det = np.rint(np.abs(np.linalg.det(B[ix]))).astype(np.int64)
        ix, det = ix[det != 0], det[det != 0]
        if not len(ix):
            continue
        adj = np.rint(np.linalg.inv(B[ix])*det[:,None,None]).astype(np.int64)
        eye = np.eye(8, dtype=np.int64)
        assert np.all(B[ix] @ adj == det[:,None,None]*eye)
        planes = (adj @ lift[ix,:,None]) if False else (adj @ lift[ix][...,None])
        slack = det[:,None]*lift - (B @ planes).squeeze(-1)
        if np.any(slack < 0) or np.any((slack == 0).sum(axis=1) != 8):
            continue
        ridges = {}
        for i, inds in enumerate(ix.tolist()):
            for j in range(8):
                r = tuple(inds[:j] + inds[j+1:])
                if r not in ridges:
                    ridges[r] = (i,j)
                else:
                    assert ridges[r] is not None
                    ridges[r] = None
        exterior = [p for p in ridges.values() if p is not None]
        if any(np.any(B @ adj[i,:,j] < 0) for i,j in exterior):
            continue
        # The certified lower simplices have disjoint interiors. If their
        # union missed an open set in P, a generic segment to it would
        # cross an unpaired ridge in the interior of P.
        for _ in range(30):
            interior = rng.integers(1, 10001, size=len(B)) @ B
            signs = interior @ adj
            if np.all(signs != 0):
                return det, adj, signs < 0
    raise ArithmeticError("Could not certify a complete generic triangulation")

def box_numerator(B):
    det, adj, opened = triangulate(B)
    h = np.zeros(9, dtype=np.int64)
    for dj, A, op in zip(det, adj, opened):
        D = int(dj)
        # Barycentric residues of all integer points modulo the ray lattice.
        X = np.zeros((1,8), dtype=np.int64)
        if D != 1:
            for g in A % D:
                if not np.any(g):
                    continue
                old = {tuple(x) for x in X.tolist()}
                step = g.copy()
                order = 1
                while tuple(step.tolist()) not in old:
                    step = (step + g) % D
                    order += 1
                    assert order <= D
                if order > 1:
                    X = ((X[None,:,:] + np.arange(order)[:,None,None]*g)
                         % D).reshape(-1,8)
                if len(X) == D:
                    break
        assert len(X) == D
        X = X + D*((X == 0) & op)
        heights = X.sum(axis=1)
        assert np.all(heights % D == 0)
        h += np.bincount(heights//D, minlength=9)
    assert h[0] == 1 and not np.any(h[7:])  # width one
    return h[:7]

def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def planar_hull(pts):
    pts = sorted(set(pts))
    def half(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and cross(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    H = half(pts) + half(reversed(pts))
    assert len(H) >= 3
    return H

def projected(layer, a, b):
    # Three times coordinate zero of the Reynolds projection. On each
    # noncentral fixed plane coordinate zero determines the whole point.
    out = []
    for v in layer:
        v1 = act(v, a, b)
        v2 = act(v1, a, b)
        assert act(v2, a, b) == v
        out.append(tuple(sum(t) for t in zip(v[0], v1[0], v2[0])))
    return planar_hull(out)

K = 26
def fixed_counts(w, top):
    c = sigma(w)-1
    C = [sum((m+c*h) % 3 == 0 for h in range(m+1)) for m in range(K+1)]
    cols = []
    for a,b in directions:
        A,T = projected(bottom,a,b), projected(top,a,b)
        normals = set()
        for H in (A,T):
            for x,y in zip(H,H[1:]+H[:1]):
                normals.add((y[1]-x[1], x[0]-y[0]))
        n = np.asarray(sorted(normals), dtype=np.int64)
        s0 = (n @ np.asarray(A).T).max(axis=1)
        s1 = (n @ np.asarray(T).T).max(axis=1)
        F = []
        for m in range(K+1):
            Z = np.array(list(product(range(-m,m+1), repeat=2)), dtype=np.int64)
            dots = 3*Z @ n.T
            # D fixes (z,0,0); S D^b fixes (z,z,omega^b*z).
            residue = Z.sum(axis=1) if a == 0 else np.zeros(len(Z), dtype=np.int64)
            total = 0
            for h in range(m+1):
                inside = (dots <= (m-h)*s0 + h*s1).all(axis=1)
                total += np.count_nonzero(inside & ((residue-m-c*h) % 3 == 0))
            F.append(total)
        cols.append(F)
    return C, cols

def poly(*fs):
    v = [1]
    for f in fs:
        v = np.convolve(v, f)
    return v

dI = poly(*([[1,0,0,-1]]*8))
dC = poly(*([[1,0,0,-1]]*2 + [[1,0,0,1,0,0,1]]*3))
dX = poly(*([[1,0,0,-1]]*2 + [[1]+[0]*8+[-1]]*2))

def run(w):
    top = orbit(w)
    h = box_numerator(cone_rows(w,top))
    I = [sum(int(v)*comb(m-i+7,7) for i,v in enumerate(h) if i <= m)
         for m in range(K+1)]
    C, X = fixed_counts(w,top)
    traces = np.array([poly(F,d)[:K+1] for F,d in
                       zip([I,C]+X, [dI,dC]+[dX]*4)])
    assert np.all(traces[:,23:] == 0)
    linear = []
    for r,s in chars:
        weights = [1,2] + [6 if (r*a+s*b)%3 == 0 else -3 for a,b in directions]
        numer = weights @ traces
        assert np.all(numer % 27 == 0)
        linear.append(numer[:23]//27)
    linear = np.array(linear)
    assert np.all((traces[0]-traces[1]) % 9 == 0)
    nonlinear = (traces[0,:23]-traces[1,:23])//9
    assert np.all(linear.sum(axis=0) + 6*nonlinear == traces[0,:23])
    tag = tuple(z[0] for z in w)
    hist = Counter(int(np.sign(x)) for x in linear.ravel())
    print("w",tag,"top orbit",len(top),"ordinary h*",h.tolist(),
          "linear sign counts",dict(sorted(hist.items())),
          "minimum in q^4..q^19",int(linear[:,4:20].min()),
          "nonlinear min",int(nonlinear.min()), flush=True)
    if tag in ((1,1,1),(1,1,-1)):
        print("  F(0..3), order I,Z,D,S,SD,SD^2:",
              [list(f[:4]) for f in [I,C]+X],
              "q^4 traces",traces[:,4].tolist(),
              "q^4 multiplicities",linear[:,4].tolist(),
              "q^22 multiplicities",linear[:,22].tolist(), flush=True)
    for j,k in zip(*np.where(linear < 0)):
        print("NEGATIVE",tag,chars[j],int(k),int(linear[j,k]),
              "traces",traces[:,k].tolist(),
              "contributing F",[(m,[int(f[m]) for f in [I,C]+X])
                               for m in range(int(k),-1,-3)], flush=True)
    return hist

# Coordinate permutations and independent omega rotations normalize G and
# preserve the bottom orbit. Thus only the counts of +units, -units and zeros
# matter (no claim that these nine types are pairwise nonisomorphic).
types = [(3,0),(2,1),(1,2),(0,3),(2,0),(1,1),(0,2),(1,0),(0,1)]
total = Counter()
for p,n in types:
    total.update(run((U,)*p + (V,)*n + (O,)*(3-p-n)))
print("All nine types, all nine linear characters, degrees 0..22:",
      dict(sorted(total.items())))
```
