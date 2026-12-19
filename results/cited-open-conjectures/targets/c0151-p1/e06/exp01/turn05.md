```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
import numpy as np

# Five of the eight hard 8-cell saturations reduce to a hub over C5.
# Eliminate the hub weight EXACTLY: mix 3-color Grams in which the hub
# has color 2 and the rim uses a 2-cut with precisely one bad edge.
# Number the rim cyclically; cut k has bad edge (k,k+1 mod 5).
# Y = E[1_{same color}]-1/3 is PSD, and every entry is >= -1/3,
# so a certificate also covers arbitrary individual edge deletions
# after duplicating any cells. All hub-related margins vanish.
K = 24
def compositions(k,n):
    if n==1:
        yield (k,)
    else:
        for i in range(k+1):
            for t in compositions(k-i,n-1):
                yield (i,)+t

p = np.array(list(compositions(K,5)),dtype=np.int64)
A = np.zeros((5,5),dtype=np.int64)
for i in range(5):
    A[i,(i+1)%5] = A[(i+1)%5,i] = 1
cuts = []
for k in range(5):
    z = [None]*5
    z[(k+1)%5] = 0
    for j in range(1,5):
        z[(k+1+j)%5] = j%2
    z = np.array(z)
    assert np.sum((z==np.roll(z,-1)))==1 and z[k]==z[(k+1)%5]
    cuts.append((z[:,None]==z).astype(np.int64))
same = np.einsum("nk,kij->nij",p,np.array(cuts))
M = 4*K*K-(3*K*A+3*same-K)**2
assert np.max(abs(M)) <= 21*K*K
N = len(p)
orders = [o for o in permutations(range(5)) if o[0]==0 and o[1]<5-o[1]]
assert len(orders)==12
print("rational PSD Grams",N,"inequivalent descending rim orders",len(orders),flush=True)

# For an ordered cone use unnormalized ray rows R, initially the five
# prefix indicators. When splitting, replace one endpoint by the sum of
# the pair. Both daughters together cover the parent, including ties.
# Keep exact integer matrices throughout; rational scalings never enter
# the acceptance test. Record a small certificate tree, not just counts.
ii,jj = np.triu_indices(5,1)
def solve_order(o):
    R = np.tril(np.ones((5,5),dtype=np.int64))
    Mo = M[:,o,:][:,:,o]
    C0 = R@Mo@R.T
    seen = Counter()
    leaves = []
    failed = []
    def visit(C,R,path,depth):
        seen["nodes"] += 1
        d = np.diagonal(C,axis1=1,axis2=2)
        T = np.minimum(C,0)
        dd = (d>=0).all(axis=1) & ((np.maximum(d,0)+T.sum(axis=2))>=0).all(axis=1)
        if dd.any():
            ids = np.flatnonzero(dd)
            # Prefer a sparse mixture to make the certificates readable.
            idx = ids[np.argmin((p[ids]>0).sum(axis=1))]
            leaves.append((path,tuple(map(int,p[idx]))))
            return
        if depth>=13 or seen["nodes"]>=1200:
            failed.append((path,R.copy()))
            return
        size = R.sum(axis=1)
        Cp = C[:,ii,jj]/(size[ii]*size[jj])
        D = d/size**2
        loss = np.maximum(0,-Cp-np.sqrt(np.maximum(D[:,ii],0)*np.maximum(D[:,jj],0)))
        vbad = np.maximum(-D,0)
        merit = loss.sum(axis=1)+2*vbad.sum(axis=1)
        elite = np.argsort(merit)[:24]
        q = R/size[:,None]
        length = ((q[ii]-q[jj])**2).sum(axis=1)
        b = np.argmax(length*(1+np.mean(loss[elite]+vbad[elite][:,ii]+vbad[elite][:,jj],axis=0)))
        i,j = int(ii[b]),int(jj[b])
        if max(size[i]+size[j],max(size)) > 100000:
            failed.append((path,R.copy()))
            return
        cross = C[:,i,:]+C[:,j,:]
        mid = C[:,i,i]+C[:,j,j]+2*C[:,i,j]
        rm = R[i]+R[j]
        for t in (i,j):
            H = C.copy()
            H[:,t,:] = cross
            H[:,:,t] = cross
            H[:,t,t] = mid
            B = R.copy()
            B[t] = rm
            visit(H,B,path+((t,j if t==i else i),),depth+1)
    visit(C0,R,(),0)
    return seen,leaves,failed

complete = 0
unresolved = []
for o in orders:
    seen,leaves,failed = solve_order(o)
    complete += not failed
    if failed:
        unresolved.append((o,failed[0][1]))
    print("order",o,"nodes",seen["nodes"],"certified/unresolved leaves",len(leaves),len(failed),
          "certificate (replace row by row+other; cut numerators)",
          leaves if len(leaves)<=6 else leaves[:2],flush=True)
print("complete orders including dihedral copies",10*complete,"/ 120",flush=True)

# At unresolved rational centroids fit both spectral signs and check
# both sides exactly, with a nonzero hub chosen at a third of total mass.
if unresolved:
    from math import lcm,gcd
    from fractions import Fraction as F
    for o,R in unresolved[:3]:
        w = [sum(F(int(x),int(row.sum())) for row,x in zip(R,R[:,j]))/5 for j in range(5)]
        den = lcm(*(x.denominator for x in w))
        wi = [int(x*2*den) for x in w]+[den]
        g = gcd(*wi)
        wi = [x//g for x in wi]
        G = np.ones((6,6),dtype=int)
        G[:5,:5] = A[np.ix_(o,o)]
        G[5,5] = 0
        n = sum(wi)
        s = np.sqrt(np.array(wi,dtype=float)/n)
        lam,V = np.linalg.eigh(s[:,None]*G*s)
        def witness(sign):
            Z = np.rint(2000*V*np.sqrt(np.maximum(sign*lam,0))/s[:,None]).astype(np.int64)
            return (Z@Z.T).astype(object)
        W = np.outer(np.array(wi,dtype=object),wi)
        H = witness(1)
        L = int((W*G*H).sum())
        H2 = int((W*H**2).sum())
        low = F(L*L,H2*n*n) if L>0 else F(0)
        up = F(int((W*(4000000*G+witness(-1))**2).sum()),4000000**2*n*n)
        print("unresolved centroid order",o,"masses in order, then hub",wi,
              "exact normalized s+ interval",str(low),str(up),
              "strict lower crossing",low>F(4,9),flush=True)
```
