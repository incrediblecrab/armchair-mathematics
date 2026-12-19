```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

G = [g for g in range(32) if g.bit_count() % 2 == 0]
signs = np.array([[1 - 2*((g >> i) & 1) for i in range(5)] for g in G], dtype=np.int64)
W = np.array([[(-1)**((a & g).bit_count() % 2) for g in G] for a in range(16)])
S = [1, 2, 4, 8, 15]  # The fifth coordinate character equals the product of the first four.
one = (1,)*5

def primitive(rows):
    return np.unique(rows // np.gcd.reduce(abs(rows), axis=1)[:, None], axis=0)

def facets(V, anchors):
    # Every facet can be moved to one containing an orbit representative.
    # Enumerate four additional points and compute the normal by exact minors.
    found = set()
    for v in anchors:
        U = V[np.any(V != v, axis=1)]
        ids = np.array(list(combinations(range(len(U)), 4)))
        D = U[ids] - v
        def minors(r, s):
            return {(i,j): D[:,r,i]*D[:,s,j] - D[:,r,j]*D[:,s,i]
                    for i,j in combinations(range(5), 2)}
        a, c = minors(0, 1), minors(2, 3)
        N = []
        for h in range(5):
            i,j,k,l = [u for u in range(5) if u != h]
            N.append((-1)**h * (
                a[i,j]*c[k,l] - a[i,k]*c[j,l] + a[i,l]*c[j,k]
                + a[j,k]*c[i,l] - a[j,l]*c[i,k] + a[k,l]*c[i,j]))
        N = np.array(N).T
        b = N @ v
        N = N * np.sign(b)[:, None]
        b = abs(b)
        ok = (b > 0) & np.all(N @ V.T <= b[:, None], axis=1)
        if ok.any():
            for row in primitive(np.column_stack((N[ok], b[ok]))):
                for n in signs * row[:5]:
                    found.add((*map(int,n), int(row[5])))
    assert found
    return np.array(sorted(found), dtype=np.int64)

def vertex_lattice(F, anchors):
    vertices = []
    for v in anchors:
        tight = F[F[:,:5] @ v == F[:,5], :5]
        if len(tight) >= 5 and Matrix(tight.tolist()).rank() == 5:
            vertices.extend(signs*v)
    V = np.unique(vertices, axis=0)
    v0 = V[0]
    B = hermite_normal_form(Matrix((V-v0).T.tolist()))
    det = int(B.det())
    adj = np.array(B.adjugate().tolist(), dtype=np.int64)
    assert det > 0 and np.all(((V-v0) @ adj.T) % det == 0)
    return v0, B.tolist(), det, adj, len(V)

def orthant_rows(F, I, twist):
    A = F[:,I] * twist
    if len(I) < 5:
        # A sign on an omitted coordinate can enforce even sign parity.
        A = abs(A)
    R = primitive(np.column_stack((A,F[:,5])))
    A,b = R[:,:-1],R[:,-1]
    # On a nonnegative orthant discard coordinatewise dominated inequalities.
    keep = []
    for j in range(len(b)):
        dominates = np.all(A*b[j] >= b[:,None]*A[j], axis=1)
        dominates[j] = False
        if not dominates.any():
            keep.append(j)
    return A[keep], b[keep]

def counts(F, cap, g, v0, det, adj):
    I = [i for i in range(5) if not ((g >> i) & 1)]
    f = len(I)
    K = 5 if g == 0 else 2*(f+1)-1
    out = np.zeros((2, K+1), dtype=np.int64)
    grid = np.indices(tuple(K*cap[I]+1), dtype=np.int64).reshape(f,-1).T
    for odd in range(2 if g == 0 else 1):
        twist = np.ones(f, dtype=np.int64)
        if odd:
            twist[0] = -1
        A,b = orthant_rows(F, I, twist)
        for start in range(0,len(grid),8192):
            X = grid[start:start+8192]
            if odd:
                X = X[np.all(X != 0,axis=1)]
            if not len(X):
                continue
            least = np.max((X @ A.T + b - 1)//b, axis=1)
            r = np.count_nonzero(X,axis=1)
            weight = np.left_shift(1, np.minimum(r,4)) if g == 0 else np.left_shift(1,r)
            residues = ((X*twist) @ adj.T[I,:]) % det
            target = (v0 @ adj.T) % det
            for k in range(K+1):
                inside = least <= k
                out[0,k] += weight[inside].sum()
                member = np.all(residues == (k*target) % det, axis=1)
                out[1,k] += weight[inside & member].sum()
    assert np.all(out[:,0] == 1)
    return out

def binom_poly(p, s):
    return np.array([comb(p,j)*s**j for j in range(p+1)], dtype=np.int64)

def numerator(N, g):
    q = g.bit_count()
    p = 6-q
    if not g:
        return np.convolve(N, binom_poly(6,-1))[:6]
    den = np.zeros(2*p+1, dtype=np.int64)
    den[::2] = binom_poly(p,-1)
    H = np.convolve(N,den)[:2*p]  # Period-two constituents have degree at most p-1.
    lhs = np.convolve(H, binom_poly(max(q-p,0),1))
    divisor = binom_poly(max(p-q,0),1)
    phi = np.zeros(6,dtype=np.int64)
    for k in range(6):
        phi[k] = (lhs[k] if k<len(lhs) else 0) - sum(
            divisor[j]*phi[k-j] for j in range(1,min(k+1,len(divisor))))
    def trim(x):
        return list(np.trim_zeros(x,'b'))
    return phi if trim(np.convolve(phi,divisor)) == trim(lhs) else None

reps = []
for u in combinations_with_replacement(range(3),5):
    reps.append(u)
    if 0 not in u:
        reps.append((-u[0],*u[1:]))
assert len(reps) == 27
summary = [Counter(),Counter()]
best = [None,None]

for w in reps:
    anchors = [np.array(one)]
    if not np.any(np.all(signs == w,axis=1)):
        anchors.append(np.array(w))
    V = np.unique(np.vstack([signs*v for v in anchors]),axis=0)
    F = facets(V,anchors)
    v0,B,det,adj,nv = vertex_lattice(F,anchors)
    cap = np.max(abs(V),axis=0)
    traces = [[],[]]
    for g in G:
        for j,N in enumerate(counts(F,cap,g,v0,det,adj)):
            traces[j].append(numerator(N,g))
    cells = []
    for j,T in enumerate(traces):
        bad = [g for g,p in zip(G,T) if p is None]
        if bad:
            summary[j]['nonpolynomial'] += 1
            cells.append(('poles',bad))
            continue
        T = np.array(T)
        M = W @ T
        assert np.all(M % 16 == 0)
        M //= 16
        assert np.array_equal(W.T @ M,T)
        D = int(T[0].sum())
        score = 2*int(M[S].sum()) - D
        effective = bool(np.all(M >= 0))
        summary[j]['effective' if effective else 'polynomial_not_effective'] += 1
        cells.append((D,score,int(M.min())))
        cert = dict(w=w, lattice=['ambient','vertex'][j], D=D, score=score,
                    vertex_base=v0.tolist() if j else None, difference_basis_columns=B if j else None,
                    graded_rows_degree_by_character=M.T.tolist(), trace_totals=T.sum(axis=1).tolist())
        if effective and (best[j] is None or score > best[j]['score']):
            best[j] = cert
        if effective and score > 0:
            print("COUNTEREXAMPLE",cert,flush=True)
    print(w,"vertices",nv,"index",det,"ambient,vertex (D,score,min) or poles:",cells,flush=True)

print("TOTALS",summary)
for cert in best:
    print("BEST EFFECTIVE",cert)
```
