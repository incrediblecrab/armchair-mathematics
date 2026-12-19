```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import combinations
from random import Random
import numpy as np

# Rank 2m, cyclic basis p0,f0,p1,f1,... . Cell j comprises two
# five-term layers; its four entries below refer to p_j,f_j,f_{j+1},f_{j+2}.
# The first layer's private coefficients are 0,0,1,1,2; its shared
# coefficient sum is a^2 for private coefficient a. The second layer
# has private coefficient 0 and shared coefficient sum 1.
# Thus taking three from each layer forces private pattern 0,1,2 in
# every first layer, and total shared coefficient 2m != 0 if 3 does not divide m.
rng = Random(310572)
def shared(t):
    x,y = rng.randrange(3),rng.randrange(3)
    return x,y,(t-x-y)%3

def random_cell():
    first = []
    for a,n in ((0,2),(1,2),(2,1)):
        s = shared(a*a)
        for j in range(n):
            first.append((a,)+(s if j==0 or rng.randrange(2)==0 else shared(a*a)))
    pool = [shared(1) for _ in range(rng.randrange(2,6))]
    second = [(0,)+rng.choice(pool) for _ in range(5)]
    return tuple(sorted(first)),tuple(sorted(second))

def subsets(layer):
    out = [(0,0,0,0,0)]
    for g in layer:
        out += [(l+1,(a+g[0])%3,(x+g[1])%3,(y+g[2])%3,(z+g[3])%3)
                for l,a,x,y,z in out]
    return out

def local(cell):
    A,B = map(subsets,cell)
    D = np.zeros((11,3,3,3),dtype=np.int64)
    for l,a,x,y,z in A:
        if a==0:
            for h,_,u,v,w in B:
                D[l+h,(x+u)%3,(y+v)%3,(z+w)%3] += 1
    assert D.sum()==384
    return D

# Eliminate each genuinely private coordinate before the cyclic trace.
# Starting footprints have width five; the exact paired transfer needs
# only the two pending shared coordinates, not 243 dense states.
def transfer(D):
    T = np.zeros((11,9,9))
    for l,x,y,z in zip(*D.nonzero()):
        for t in range(3):
            T[l,3*((-x)%3)+t,3*((t+y)%3)+z] += D[l,x,y,z]
    return T

cells,Ts,seen = [],[],set()
draws = 0
while len(cells)<64:
    draws += 1
    cell = random_cell()
    if cell in seen:
        continue
    seen.add(cell)
    D = local(cell)
    if D[6,0,0,0] == 0:  # no independent six-term solution per cell
        cells.append(cell)
        Ts.append(transfer(D))
T = np.array(Ts)

def extend(A,B):
    C = np.zeros((len(A),A.shape[1]+10,9,9))
    for h in range(11):
        C[:,h:h+A.shape[1]] += A @ B[:,h:h+1]
    return C

def features(A,b,k,right=False):
    a = (A.shape[1]-1)//10
    X = A[:,max(0,k-10*b):min(k,10*a)+1]
    if right:
        X = X[:,::-1].swapaxes(-2,-1)
    return np.ascontiguousarray(X).reshape(len(A),-1)

P2 = extend(T,T)
F = features(P2,2,24) @ features(P2,2,24,True).T
assert np.array_equal(F,F.T) and 384**4 < 2**53
i,j = min(combinations(range(64),2),key=lambda p:F[p])
h = min((v for v in range(64) if v not in (i,j)),
        key=lambda v:(F[i,v]+F[j,v],v))
ids = [i,j,h]
print("draws",draws,"screened AABB",F.size,"zeros",int((F==0).sum()),
      "min",int(F.min()),"selected",ids,flush=True)
for d,k in enumerate(ids):
    print("symbol",d,"layers",cells[k],flush=True)

B = T[ids]
P = {1:B}
for d in range(2,7):
    old = P[d-1]
    C = np.empty((3**d,10*d+1,9,9))
    for j in range(3):
        C[j::3] = extend(old,B[j:j+1])
    P[d] = C
assert 384**6 < 2**53

# Exact dot products beyond 2^53: each small-limb dot product fits the
# integer significand, then reconstruct the full count in Python integers.
base = 2**18
def limbs(X):
    V = X.astype(np.uint64)
    out = []
    while V.any():
        out.append((V%base).astype(np.float64))
        V //= base
    return out

def dot(X,Y):
    assert X.shape[1]*(base-1)**2 < 2**53
    L = limbs(X)
    C = np.zeros((len(X),len(Y[0])),dtype=object)
    for u,A in enumerate(L):
        for v,B in enumerate(Y):
            C += (A @ B.T).astype(np.uint64).astype(object) * base**(u+v)
    return C

def digits(x,n):
    return ''.join(str(x//3**j%3) for j in reversed(range(n)))

def direct(word):
    m=len(word)
    D=np.zeros((6*m+1,)+(3,)*(2*m),dtype=np.int64)
    zero=(0,)*(2*m+1)
    D[zero]=1
    for j,c in enumerate(word):
        for layer in cells[ids[int(c)]]:
            for a,x,y,z in layer:
                g=[0]*(2*m)
                g[2*j]=a
                for t,v in enumerate((x,y,z)):
                    g[2*((j+t)%m)+1]=v
                D[1:] += np.roll(D[:-1],tuple(g),axis=tuple(range(1,2*m+1)))
    return int(D[(6*m,)+zero[1:]])

for m in (4,5,7,8,10,11):
    a,b=m//2,m-m//2
    Y=limbs(features(P[b],a,6*m,True))
    zeros,best=0,None
    for start in range(0,len(P[a]),32):
        F=dot(features(P[a][start:start+32],b,6*m),Y)
        zeros+=int(np.count_nonzero(F==0))
        u,v=np.unravel_index(F.argmin(),F.shape)
        item=int(F[u,v]),digits(start+int(u),a)+digits(int(v),b)
        if best is None or item<best:
            best=item
    if m==4:
        assert direct(best[1])==best[0]
    print("private r",2*m,"indexed target",6*m,"words",3**m,
          "all-three-per-layer solutions",0,"full-count zeros",zeros,
          "minimum and word",best,flush=True)
    if zeros:
        break
```
