```python
import itertools as it
import math
from collections import Counter
import numpy as np

P = [(i,j) for i in range(9) for j in range(9-i)]
idx = {p:k for k,p in enumerate(P)}
sites = [(2,2),(3,2),(2,3),(3,3)]
R = []
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for x,y in P:
        p = (x+a[0],y+a[1]); q = (x+b[0],y+b[1])
        s = (p[0]+b[0],p[1]+b[1])
        if {p,q,s} <= idx.keys():
            row = np.zeros(45,dtype=int)
            row[[idx[p],idx[q]]] = 1
            row[[idx[x,y],idx[s]]] = -1
            R.append(row)
R = np.array(R)
assert R.shape == (84,45)
S = R[:,[idx[p] for p in sites]]
K = np.unique(S[np.any(S,axis=1)],axis=0)

def canon(x):
    return tuple(map(int,x if next(a for a in x if a)>0 else -x))
C = np.array(sorted({canon(x) for x in np.vstack((K,np.eye(4,dtype=int)))}))
def det(a):
    x,y,z = a
    return int(x[0]*(y[1]*z[2]-y[2]*z[1])
               +x[1]*(y[2]*z[0]-y[0]*z[2])
               +x[2]*(y[0]*z[1]-y[1]*z[0]))
rays = set()
for I in it.combinations(C,3):
    A = np.array(I)
    v = np.array([(-1)**j*det(np.delete(A,j,axis=1)) for j in range(4)])
    if v.any():
        rays.add(canon(v//math.gcd(*v)))
# Each conformality chamber is pointed by the coordinate hyperplanes.
# In a conic representation on <=4 primitive rays, a coefficient >=1
# gives a conformal subtraction. This bounds every indecomposable move.
B = 4*np.max(np.abs(list(rays)),axis=0)
X0 = np.array(list(it.product(*(range(int(b)+1) for b in B))),dtype=np.int16)
Gset = set()
for sg in it.product((-1,1),repeat=4):
    X = X0*np.array(sg,dtype=np.int16)
    Y = X@C.astype(np.int16).T
    ix = np.argsort(abs(Y).sum(axis=1),kind="stable")
    X,Y = X[ix],Y[ix]
    live = np.ones(len(Y),dtype=bool)
    live[0] = False
    while live.any():
        j = int(live.argmax())
        w = Y[j]
        Gset.add(tuple(map(int,X[j])))
        mask = live.copy()
        for k in w.nonzero()[0]:
            mask &= Y[:,k]>=w[k] if w[k]>0 else Y[:,k]<=w[k]
        live[mask] = False
G = np.array(sorted(Gset))
print("nonzero projected rows, hyperplanes, unoriented rays, indecomposable moves:",
      len(K),len(C),len(rays),len(G),"certified enumeration box +/-",B.tolist(),flush=True)

# With only three noncollinear hives every edge is indecomposable:
# a proper conformal split gives both intermediate hives; if these
# coincide, the three hives would be collinear.
T = []
nexposed = 0
for u in G:
    if u[0]>=0 or u[1]<=0: continue
    for v in G:
        if v[0]>=0 or v[1]>=u[1] or sum(v[:2])>=min(0,sum(u[:2])): continue
        if tuple(v-u) not in Gset: continue
        nexposed += 1
        tri = np.array([np.zeros(4,int),u,v])
        tri_set = set(map(tuple,tri))
        forbid = np.array(sorted({tuple(x+y) for x in tri for y in G}-tri_set))
        need = -(forbid@K.T)
        ell = -(tri@K.T).min(axis=0)
        if not (need<=ell).all(axis=1).any():
            T.append((tri,need,ell))
print("exposed ordered edge triples:",nexposed,
      "without a forced fourth at minimum formal slacks:",len(T),flush=True)

for m,sign in it.product((2,3),(1,-1)):
    g = sign*np.array([0,0,1,-1])
    stats = Counter()
    survivors = []
    for tri,need,ell in T:
        # Decompose z-m*h_max into conformal moves, with h_max a g-maximal
        # base vertex. Some summand y has g*y>0, and m*h_max+y is feasible.
        # Thus this finite list covers unbounded z; it does not bound b.
        a = tri[np.argmax(tri@g)]
        good = []
        for y in G[G@g>0]:
            w = m*a+y
            # Integer anchor slacks must dominate ceil(-K*w/m).
            bound = np.maximum(ell,-((K@w)//m))
            stats["tested"] += 1
            if (need<=bound).all(axis=1).any(): continue
            good.append(tuple(map(int,y)))
        if good:
            survivors.append((tri[1:].tolist(),good))
            stats["surviving witnesses"] += len(good)
    print("scale/sign",m,sign,dict(stats),"surviving ordered triangles",len(survivors),
          "distinct (p,q) edge projections",
          len({tuple(tuple(x[:2]) for x in pair) for pair,_ in survivors}),flush=True)
    if len(survivors)<=24:
        for pair,good in survivors:
            print("  u,v",pair,"primitive escapes",good)
    else:
        print("  first two",survivors[:2])
```
