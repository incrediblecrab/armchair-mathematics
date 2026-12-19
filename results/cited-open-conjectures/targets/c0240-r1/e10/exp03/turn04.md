```python
from itertools import combinations
from collections import Counter
import numpy as np

P = [(t, int(j==1), int(j==2), int(j==3))
     for j,L in enumerate((3,3,2,2)) for t in range(L)]
dif = {tuple(x-y for x,y in zip(p,q)) for p in P for q in P}
rows = {min(tuple(x-y for x,y in zip(p,q)),tuple(y-x for x,y in zip(p,q)))
        for p,q in combinations(dif,2)}
def primitive(X):
    g = np.gcd.reduce(np.abs(X),axis=1)
    X = X[g!=0]//g[g!=0,None]
    X *= np.sign(X[np.arange(len(X)),(X!=0).argmax(axis=1)])[:,None]
    return np.unique(X,axis=0)

R = np.array(sorted(rows),dtype=np.int64)
U = primitive(R)
L = np.array(P,dtype=np.int64)
ab = list(combinations(range(4),2))
i,j = np.triu_indices(len(U),1)
W = primitive(np.column_stack([U[i,a]*U[j,b]-U[i,b]*U[j,a] for a,b in ab]))
ijk = np.array(list(combinations(range(len(U)),3)),dtype=np.int32)
a,b,c = (U[ijk[:,j]] for j in range(3))
def det3(i,j,k):
    return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j]) -
            a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i]) +
            a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
N = primitive(np.column_stack([(-1)**i*det3(*(j for j in range(4) if j!=i))
                               for i in range(4)]))
# Choose a tangent generic on each rational flat of pair-difference equalities.
# Base K is larger than every coefficient of a tested row after projection.
K = 2048
v = np.array([1,K,K*K,K**3],dtype=np.int64)
r1 = ((U*U).sum(axis=1)[:,None]*v)-(U@v)[:,None]*U
skew = np.zeros((len(W),4,4),dtype=np.int64)
for j,(a,b) in enumerate(ab):
    skew[:,a,b] = W[:,5-j]*[1,-1,1,1,-1,1][j]
    skew[:,b,a] = -skew[:,a,b]
r2 = skew@v
assert max(4*int(np.max(np.abs(R)))*int(np.max(np.abs(skew))),
           8*int(np.max(np.abs(R)))*int(np.max((U*U).sum(axis=1)))) < K
S = [1]
for m in range(1,1024):
    b = m&-m
    z = S[m^b]
    S.append(z|(z<<b))

def relaxation(coords):
    # For projected shift h, any distinct actual shifts with that projection
    # taking X into D use distinct predecessors y for each fixed point x in X.
    fibers = Counter(coords)
    shifts = {x-y for x in fibers for y in fibers}
    one = two = three = 0
    for h in shifts:
        mult = [fibers.get(x-h,0) for x in coords]
        for j in range(1,max(mult)+1):
            t = S[sum(1<<i for i,k in enumerate(mult) if k>=j)]
            three |= two&t
            two |= one&t
            one |= t
    return three.bit_count()

for rank,T in enumerate((v[None,:],r1,r2,N)):
    sizes = Counter()
    potential = Counter()
    examples = []
    for u,xs in zip(T,(T@L.T).tolist()):
        e = relaxation(xs)
        sizes[e] += 1
        if e>=342:
            potential[(bool(u[0]),len(set(xs)))] += 1
            if len(examples)<5:
                examples.append((list(map(int,u)),e))
    print("rational rank",rank,"flats",len(T),"max relaxed E",max(sizes),
          "flats with E>=342",sum(potential.values()),
          "by (step tangent nonzero,distinct projected points)",sorted(potential.items()),
          "examples",examples,flush=True)
```
