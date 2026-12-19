```python
from itertools import combinations, product
from functools import lru_cache
from math import comb
import numpy as np

def polygon(points):
    pts = sorted(set(points))
    def half(seq):
        out = []
        for x,y in seq:
            while len(out) >= 2:
                (a,b),(c,d) = out[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                out.pop()
            out.append((x,y))
        return out
    return half(pts)[:-1] + half(pts[::-1])[:-1]

@lru_cache(None)
def subsets(N):
    A = np.array(list(combinations(range(N),5)), dtype=int)
    B = np.array(list(combinations(range(N),6)), dtype=int)
    table = np.array([[comb(i,j) for i in range(N)] for j in range(6)])
    def rank(T):
        return sum(table[j+1,T[:,j]] for j in range(5))
    lookup = np.empty(len(A), dtype=int)
    lookup[rank(A)] = np.arange(len(A))
    faces = np.column_stack([lookup[rank(np.delete(B,j,axis=1))] for j in range(6)])
    return A,B,faces

def det(M):
    k = M.shape[-1]
    if k == 1:
        return M[:,0,0]
    return sum((-1)**j * M[:,j,0] * det(np.delete(M[:,:,1:],j,axis=1))
               for j in range(k))

def triangulate(I,b,p,q,J,n,axial):
    # (u,z,v,r), r=2w.  R is the projection onto (u,z).
    proj = [(1,i) for i in I] + [(0,b),(p,J)] + ([(0,1)] if axial else [])
    R = polygon(proj + [(-x,-y) for x,y in proj])
    if len(R) < 3:
        return None
    V = {(u,z,0,0) for u,z in R} | {(0,0,0,0)}
    V.update((0,z,0,r) for z in (-b,0,b) for r in (-2*n,2*n))
    V.update((c*p,c*J,a*c,a*q) for a,c in product((1,-1),repeat=2))
    V = sorted(V)
    def act(t,a,c):
        u,z,v,r = t
        return (c*u,c*z,a*c*v,a*r)
    perms = [np.array([V.index(act(t,a,c)) for t in V])
             for a,c in product((1,-1), repeat=2)]
    orb = np.min(perms,axis=0)
    u,z,v,r = np.array(V,dtype=np.int64).T
    # Successive infinitesimal lifting heights, all constant on G-orbits.
    W = np.column_stack([abs(v), (v==0)*abs(r),
                         -((v==0)&(u==0)&(z==0)).astype(int)]
                        + [(orb==o).astype(int) for o in sorted(set(orb))])
    X = np.column_stack([u,z,v,(r-v)//2])
    A,B,faces = subsets(len(V))
    D = det(X[A[:,1:]] - X[A[:,:1]])
    # For each set of six points, alternating affine minors give the
    # dependence. Its first nonzero height pairing gives the exact lift sign.
    C = D[faces] * np.array([1,-1,1,-1,1,-1])
    residual = (C[:,:,None]*W[B]).sum(axis=1)
    sg = np.sign(residual[np.arange(len(B)),(residual!=0).argmax(axis=1)])
    below = np.zeros(len(A),dtype=bool)
    coplanar = np.zeros(len(A),dtype=bool)
    below[faces[C*sg[:,None]<0]] = True
    coplanar[faces[(C!=0)&(sg[:,None]==0)]] = True
    lower = (D!=0)&~below
    assert np.any(lower) and not coplanar[lower].any()
    simplices = set(map(tuple,A[lower]))
    assert all({tuple(sorted(perm[list(T)])) for T in simplices} == simplices
               for perm in perms)
    for T in A[lower]:
        assert v[T].min() >= 0 or v[T].max() <= 0
        S = T[v[T]==0]
        assert len(set(orb[S])) == len(S)
    return len(V),int(lower.sum()),int(abs(D[lower]).sum())

stats = []
for I,b,p,J,n in product(((0,), (0,1), (-1,1), (-2,3)),(0,2),(0,1),(-1,0,3),(1,3,7)):
    for q in sorted({1,2*n-1}):
        for axial in ((False,True) if b==0 else (False,)):
            val = triangulate(I,b,p,q,J,n,axial)
            if val is not None:
                stats.append(val)
print("Certified invariant regular lattice triangulations:",len(stats))
print("Ranges (configuration size, maximal simplices, normalized volume):",
      list(zip(np.min(stats,axis=0).tolist(),np.max(stats,axis=0).tolist())))
for key in [((0,1),0,0,1,0,n,False) for n in (1,2,3,8,32)] + [
    ((-2,3),2,1,13,-1,7,False), ((0,),0,1,5,3,3,True)]:
    result = triangulate(*key)
    print("key",key,"->",result)
    if key[0]==(0,1):
        assert result[2] == 4*(4*key[5]+2)
```
