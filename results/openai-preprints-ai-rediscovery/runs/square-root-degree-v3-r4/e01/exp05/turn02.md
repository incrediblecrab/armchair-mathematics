```python
from itertools import product
from math import comb, prod
import numpy as np

b = (3,3,3,4)
L = [[w for w in product(*(range(n+1) for n in b)) if sum(w)==k]
     for k in range(5)]
def mult(w):
    return prod(comb(n,i) for n,i in zip(b,w))
def profiles(k,target):
    weights = [mult(w) for w in L[k]]
    def rec(j,r,chosen):
        if r==0:
            yield tuple(chosen)
            return
        for i in range(j,len(weights)):
            if weights[i]<=r:
                yield from rec(i+1,r-weights[i],chosen+[i])
    return list(rec(0,target,[]))
P = [[()], [(L[1].index((1,0,0,0)),)]] + [
    profiles(k,r) for k,r in [(2,12),(3,10),(4,10)]]

# a_j denotes the multilinear coefficient vector of the negative indicator
# on j-sets, in 0/1 input variables. U_{ij} sums over j-set supersets.
# Antipodality and degree <= 5 give 2a4+U45*a5=0 and
# 2a2+U23*a3+U24*a4+U25*a5=0. Since U24*U45=3U25,
# it is necessary that 6a2+3U23*a3+U24*a4=0.
def U(i,j):
    return np.array([[prod(comb(n-x,y-x) if y>=x else 0
                           for n,x,y in zip(b,t,s)) for s in L[j]] for t in L[i]],
                    dtype=np.int64)
def mob(j,k):
    return (-1)**(j-k)*np.array([[prod(comb(x,y) for x,y in zip(s,t))
                                  for t in L[k]] for s in L[j]],dtype=np.int64)
R = [sum(c*U(2,j)@mob(j,k) for j,c in [(2,6),(3,3),(4,1)] if j>=k)
     for k in range(5)]
v = [[R[k][:,list(p)].sum(axis=1) for p in P[k]] for k in range(5)]
print("Layer choices after fixing the weight-one orbit:", list(map(len,P)))
base = v[0][0]+v[1][0]
hist = {}
survivors = []
for i,j,h in product(*(range(len(P[k])) for k in (2,3,4))):
    residual = base+v[2][i]+v[3][j]+v[4][h]
    nbad = int(np.count_nonzero(residual))
    hist[nbad] = hist.get(nbad,0)+1
    if nbad==0:
        survivors.append((i,j,h))
print("Histogram by number of violated 2-set orbit identities:",sorted(hist.items()))
print("Surviving low-layer tables:",len(survivors))
for p in survivors[:4]:
    print([[L[k][u] for u in P[k][idx]] for k,idx in zip((2,3,4),p)])
```
