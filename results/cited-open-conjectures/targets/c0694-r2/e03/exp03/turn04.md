```python
from itertools import permutations
from collections import Counter
import math
import numpy as np
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Use a necessary projection, not an additional symmetry assumption. Fix
# a partial matching B with m edges stabilized by k:x->3x mod 11: pair
# 3^i with 2*3^i (mod 11), then add m-5 edges among its six fixed points.
# Count the selected (C5,H)-columns by the H-orbit of B's image.
# On partial matchings pre- and post-swapping have the same neighborhood
# after conjugating the transposition. The block transfer is thus exact.
H = np.empty((322560,16),np.uint8)
z = 0
for a,b,c,d in permutations(range(1,16),4):
    if c == a^b or d in (a^b,a^c,b^c,a^b^c):
        continue
    L = [0]
    for v in (a,b,c,d):
        L += [x^v for x in L]
    H[z:z+16] = np.arange(16,dtype=np.uint8)[:,None]^np.array(L,np.uint8)
    z += 16
assert z == len(H)
T = [(i,j) for i in range(16) for j in range(i)]
paircode = np.array([[min(i,j)*16+max(i,j) for j in range(16)]
                     for i in range(16)],dtype=np.uint8)

# Encode a matching by its sorted list of pair codes, packed into uint64.
def encode(p):
    p = np.sort(p,axis=-1)
    w = np.zeros(p.shape[:-1],dtype=np.uint64)
    for i in range(p.shape[-1]):
        w = (w << np.uint64(8)) | p[...,i]
    return w
def decode(x,m):
    return [((x>>(8*i+4))&15,(x>>(8*i))&15) for i in range(m)]
def swaps(e):
    u,v = np.array(e).T
    P = np.tile(np.arange(16,dtype=np.uint8),(120,1))
    for j,(a,b) in enumerate(T):
        P[j,a],P[j,b] = b,a
    return encode(paircode[P[:,u],P[:,v]])

def val(x,p,k):
    if not x: return k
    v=0
    while x%p==0:
        x//=p; v+=1
    return v
def obstruction(A,q,p,k):
    m=p**k
    n=len(q)
    B=A.copy()%m
    U=np.eye(n,dtype=np.int64)
    for r in range(n):
        for i in range(r,n):
            d=p**min(val(int(x),p,k) for x in B[i,r:])
            if int(U[i]@q)%d:
                w=U[i]%d
                assert not (w@A%d).any() and int(w@q)%d
                return d,int(w@q)%d,w.tolist()
        sub=B[r:,r:]
        nz=np.argwhere(sub!=0)
        if not len(nz): break
        i,j=min(nz,key=lambda ij:val(int(sub[tuple(ij)]),p,k))
        i,j=int(i)+r,int(j)+r
        B[[r,i]]=B[[i,r]]
        U[[r,i]]=U[[i,r]]
        B[:,[r,j]]=B[:,[j,r]]
        x=int(B[r,r]); d=p**val(x)
        unit=pow(x//d,-1,m)
        B[r]=B[r]*unit%m
        U[r]=U[r]*unit%m
        f=B[r+1:,r].copy()//d
        B[r+1:]=(B[r+1:]-f[:,None]*B[r])%m
        U[r+1:]=(U[r+1:]-f[:,None]*U[r])%m
    return None

for m in (8,5,7,6):
    e=[(pow(3,i,11),2*pow(3,i,11)%11) for i in range(5)]
    e+=list(zip([0,12,14],[11,13,15]))[:m-5]
    start=int(encode(np.array([paircode[i,j] for i,j in e])))
    # Only the keys of encountered transposition neighbors need lookup.
    # Record each full H-orbit as a sorted array and search in batches.
    keys = [start]
    orbits,neighbors,sizes = [],[],[]
    while len(orbits)<len(keys):
        g=keys[len(orbits)]
        e=decode(g,m)
        u,v=np.array(e).T
        orbit=np.unique(encode(paircode[H[:,u],H[:,v]]))
        orbits.append(orbit)
        sizes.append(len(orbit))
        adj=swaps(e)
        neighbors.append(adj)
        # Discover missing orbits one at a time: unknown neighbors from
        # this row can be H-equivalent even if their encodings differ.
        alladj=np.unique(np.concatenate(neighbors))
        for orb in orbits:
            pos=np.searchsorted(orb,alladj)
            alladj=alladj[orb[np.minimum(pos,len(orb)-1)]!=alladj]
        if len(alladj):
            keys.append(int(alladj[0]))
    total=math.factorial(16)//(math.factorial(16-2*m)*2**m*math.factorial(m))
    assert sum(sizes)==total
    n=len(keys)
    A=np.zeros((n,n),dtype=np.int64)
    adj=np.array(neighbors)
    for i,orb in enumerate(orbits):
        pos=np.searchsorted(orb,adj)
        A[i,:]=(orb[np.minimum(pos,len(orb)-1)]==adj).sum(axis=1)
    assert (A.sum(axis=0)==120).all()
    # Both parities are equinumerous above each matching (swap two
    # endpoints of an edge). Each C5 x H column has full size 5*|H|.
    stab=math.factorial(16)//total
    q=np.array([divmod(v*stab,2*5*len(H))[0] for v in sizes],dtype=np.int64)
    assert all(v*stab%(2*5*len(H))==0 for v in sizes)
    assert np.array_equal(A@q,120*q) and q.sum()==6486480
    print("m",m,"H-orbits",n,"q mod 120 histogram",sorted(Counter(q%120).items()),flush=True)
    np.savez_compressed("square55_matching_%d.npz"%m,A=A,q=q,keys=np.array(keys,dtype=np.uint64))
    for p,k in ((5,5),(2,8),(3,5)):
        cert=obstruction(A,q,p,k)
        print("p",p,"dual",cert,flush=True)
        if cert:
            print("Weights by matching representative:",
                  [(decode(b,m),w) for b,w in zip(keys,cert[2]) if w],flush=True)
            break
    if cert: break
    N=DomainMatrix.from_Matrix(Matrix(A.tolist())).nullspace().primitive()[1].to_Matrix()
    fixed=[i for i in range(n) if not any(N[:,i])]
    print("rational nullity",N.rows,"forced noninteger counts",
          [(i,int(q[i])) for i in fixed if q[i]%120],flush=True)
```
