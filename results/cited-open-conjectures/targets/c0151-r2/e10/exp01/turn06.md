```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
import numpy as np
from collections import Counter
from itertools import combinations, product
from scipy.optimize import linprog

# Cover the entire nonnegative weight cone of each remaining saturated
# edge-search envelope, including every one of its spanning subgraphs.
masks = [0x6fffcebb66f, 0xf77f8db76ef, 0x16fff89af7af,
         0xf7ff8d376ef, 0x1ceff8db76ef]
t = 10
I,J = np.triu_indices(t,1)
E = len(I)
scale = 1 << 22

def pool(m):
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(m>>i)&1 for i in range(E)]
    def color(cols):
        i = len(cols)
        return i==t or any(
            all(cols[j]!=c or not A[i,j] for j in range(i)) and color(cols+[c])
            for c in range(min(5,2+max(cols,default=-1))))
    assert color([])
    Q = {}
    def add(B):
        B = B//int(np.gcd.reduce(np.abs(B.ravel())))
        shift = scale.bit_length()-int(np.abs(B).max()).bit_length()
        B = B << shift if shift>=0 else B >> (-shift)
        assert np.abs(B).max() < 2*scale
        Q[B.tobytes()] = B
    def gram(G,d):
        assert int(np.abs(G).max()+d)<10**8
        add(9*d*d-16*np.maximum(G**2,(d*A+G)**2))
    add(45-64*A)
    unit = 12*np.eye(4,dtype=np.int64)
    for K in combinations(range(t),4):
        if not all(A[i,j] for i,j in combinations(K,2)):
            continue
        choices = []
        for i in range(t):
            s = np.flatnonzero(A[i,list(K)]==0)
            assert len(s)
            opts = list(unit[s])
            if len(s)>1:
                opts.append(unit[s].sum(axis=0)//len(s))
            choices.append(opts)
        for B in product(*choices):
            B = np.array(B)
            gram(B@B.T-36,144)
    rng = np.random.default_rng(4113)
    for beta in (0,1,3,5):
        for j in range(1 if beta==0 else 25):
            u = np.exp(rng.uniform(-beta/2,0,t))
            e,V = np.linalg.eigh(A*u[:,None]*u)
            H = np.rint(32*V*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
            gram(H@H.T,1024)
    return A,np.array(list(Q.values()))

# M is copositive if its diagonal and negative off-diagonal entries form
# a PSD matrix, since the discarded entries are nonnegative. Fraction-free
# symmetric elimination, allowing exact singular blocks.
def psd_minor(M):
    if np.min(M.diagonal())<0:
        return False
    N = np.minimum(M,0)
    active = np.flatnonzero(np.any(N<0,axis=1))
    if not len(active):
        return True
    N = N[np.ix_(active,active)].tolist()
    for k,i in enumerate(active):
        N[k][k] = int(M[i,i])
    den = 1
    while N:
        a = N[0][0]
        if a<0 or (a==0 and any(N[0][1:])):
            return False
        if a==0:
            N = [row[1:] for row in N[1:]]
        else:
            N = [[(a*N[i][j]-N[i][0]*N[0][j])//den
                  for j in range(1,len(N))] for i in range(1,len(N))]
            den = a
    return True

# LP only proposes a nonnegative integer combination of witnesses.
# If its quadratic is nonnegative, at least one constituent is nonnegative.
incident = np.zeros((t,E))
incident[I,np.arange(E)] = incident[J,np.arange(E)] = 1
aux = np.vstack((incident,-np.eye(E)))
def mixture(B,idx):
    L = len(idx)
    diag = B[idx].diagonal(axis1=1,axis2=2)
    base = np.concatenate((diag,B[idx][:,I,J]),axis=1).T/scale
    # Allocate diagonal mass to PSD multiples of (e_i-e_j)(e_i-e_j)'.
    U = np.column_stack((-base,aux,np.ones(t+E)))
    obj = np.r_[np.zeros(L+E),-1.]
    sol = linprog(obj,A_ub=U,b_ub=np.zeros(t+E),
                  A_eq=np.r_[np.ones(L),np.zeros(E+1)][None,:],b_eq=[1.],
                  bounds=[(0,None)]*(L+E)+[(None,None)],method="highs")
    if not sol.success or sol.x[-1]<-1e-8:
        return False
    for d in (1000,10**6,10**9):
        a = np.rint(sol.x[:L]*d).astype(np.int64)
        if a.any() and psd_minor(np.einsum("i,ijk->jk",a,B[idx])):
            return True
    return False

def run(mask,limit):
    start = time.monotonic()
    A,B = pool(mask)
    M = len(B)
    stats = Counter()
    stack = [(B,np.eye(t),0)]
    deepest = None
    while stack and time.monotonic()-start<limit:
        B,V,depth = stack.pop()
        stats["nodes"] += 1
        stats["max depth"] = max(stats["max depth"],depth)
        diag = B.diagonal(axis1=1,axis2=2)
        off = B[:,I,J]
        gooddiag = (diag>=0).all(axis=1)
        if (gooddiag & (off>=0).all(axis=1)).any():
            stats["entrywise"] += 1
            continue
        # First use the cheap 2-by-2 PSD test: divide each diagonal
        # equally among its incident negative pair coefficients.
        deg = (B<0).sum(axis=2)
        bad = ((np.minimum(off,0)**2)*(deg[:,I]*deg[:,J]) >
               np.maximum(diag[:,I],0)*np.maximum(diag[:,J],0))
        if (gooddiag & ~bad.any(axis=1)).any():
            stats["pair PSD"] += 1
            continue
        cost = (16*(diag<0).sum(axis=1)+bad.sum(axis=1)
                + np.maximum(-off.min(axis=1),0)/(8*scale))
        rank = np.argsort(cost,kind="stable")
        if any(psd_minor(B[j]) for j in rank[:8] if gooddiag[j]):
            stats["exact PSD"] += 1
            continue
        if depth>=2:
            # Diversify the combination by including witnesses that score
            # best on the specific pairs missed by the leading witness.
            miss = np.flatnonzero(bad[rank[0]])
            idx = np.unique(np.r_[0,rank[:24],
                                 np.argmax(off[:,miss],axis=0) if len(miss) else
                                 np.empty(0,dtype=int)])
            if mixture(B,idx):
                stats["certified mixture"] += 1
                continue
        if depth>=48:
            stats["depth-limited"] += 1
            if deepest is None:
                deepest = np.round(V.mean(axis=0),7).tolist()
            if stats["depth-limited"]>=5:
                break
            continue
        dist = ((V[I]-V[J])**2).sum(axis=1)
        j = rank[0]
        candidates = bad[j].copy()
        if not gooddiag[j]:
            candidates |= (diag[j,I]<0) | (diag[j,J]<0)
        if not candidates.any() or depth%9==8:
            candidates[:] = True
        cut = int(np.argmax(dist*(1+np.maximum(-off[j],0)/scale)*candidates))
        i,j = int(I[cut]),int(J[cut])
        # Exact midpoint pullback, componentwise rounded DOWN; sign tests
        # on the integer lower matrix are sufficient on the entire child.
        row = (B[:,i,:]+B[:,j,:])//2
        center = (diag[:,i]+2*B[:,i,j]+diag[:,j])//4
        v = (V[i]+V[j])/2
        for k in (i,j):
            T = B.copy()
            T[:,k,:] = T[:,:,k] = row
            T[:,k,k] = center
            W = V.copy()
            W[k] = v
            stack.append((T,W,depth+1))
    print(hex(mask),"initial witnesses",M,"full unbounded cone certified",
          not stack and not stats["depth-limited"],"open nodes",len(stack),
          "statistics",dict(stats),"sample unproved barycenter",deepest,
          "seconds",round(time.monotonic()-start,2),flush=True)

for m in masks:
    run(m,49)
```
