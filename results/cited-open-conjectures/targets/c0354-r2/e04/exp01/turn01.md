```python
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

N, M = 30, 170532508

def factor(d):
    e = d - d % 2
    return (1 << (d-e)) * sum(comb(e,k) for k in range(e//2+1,e+1))

bench = {a: factor(a)*factor(N-a) for a in range(2,29)}
assert bench[14] == max(bench.values()) == M
print("product benchmark", M, "maximizing splits", [a for a in bench if bench[a] == M])

# Q and R remove a,c positions from [14] and add b,d from its complement.
# i,j are the two overlap sizes of these modifications.
def orbits():
    types = sorted((a,b) for a in range(5) for b in range(5-a)
                   if 14-a+b in (12,14,16))
    for (a,b),(c,d) in combinations_with_replacement(types,2):
        for i in range(min(a,c)+1):
            for j in range(min(b,d)+1):
                yield (a,b,c,d,i,j)

def data(key):
    a,b,c,d,i,j = key
    # Cell index is the three-bit membership mask PQR of a coordinate.
    sizes = np.array([16-b-d+j, d-j, b-j, j, i, a-i, c-i, 14-a-c+i])
    masks = np.flatnonzero(sizes)
    sizes = sizes[masks]
    x = np.indices(tuple(sizes+1), dtype=np.int8).reshape(len(sizes),-1).T
    w = np.ones(len(x),dtype=np.int64)
    for k,s in enumerate(sizes):
        w *= np.array([comb(int(s),v) for v in range(s+1)])[x[:,k]]
    rank = x.sum(axis=1)
    def member(bit):
        inside = (masks & bit) != 0
        h = sum(sizes[inside])//2
        ones = x[:,inside].sum(axis=1)
        return (ones >= h+1) & (rank-ones <= 14-h)
    P,Q,R = (member(bit) for bit in (4,2,1))
    assert w[P].sum() == M and w.sum() == 1 << N
    add = np.flatnonzero((Q|R) & ~P)
    old = np.flatnonzero(P & ~(Q&R))  # P intersect Q intersect R has no neighbors.
    return sizes.astype(np.int8), x, w, P, Q, R, add, old

def conflicts(x,y,sizes):
    # min common zeros = min common ones + 30 - rank(x) - rank(y).
    # All counts, including the pairwise minima, fit in signed int8.
    rx,ry = x.sum(axis=1,dtype=np.int8),y.sum(axis=1,dtype=np.int8)
    rows,cols = [],[]
    for start in range(0,len(x),96):
        z = x[start:start+96]
        one = np.zeros((len(z),len(y)),dtype=np.int8)
        for k,s in enumerate(sizes):
            v = z[:,k,None]+y[:,k]-s
            one += np.maximum(v,0,out=v)
        u,v = np.nonzero(one < np.maximum(2,rx[start:start+96,None]+ry-28))
        rows.append(start+u)
        cols.append(v)
    if not rows:
        return np.empty(0,dtype=int),np.empty(0,dtype=int)
    return np.concatenate(rows),np.concatenate(cols)

def hall(wa,wp,u,v):
    na,np_ = len(wa),len(wp)
    supply = int(wa.sum())
    if not supply:
        return 0
    source,sink = na+np_,na+np_+1
    row = np.r_[np.full(na,source),u,na+np.arange(np_)]
    col = np.r_[np.arange(na),na+v,np.full(np_,sink)]
    cap = np.r_[wa,np.full(len(u),supply+1),wp]
    net = csr_matrix((cap,(row,col)),shape=(sink+1,sink+1))
    return int(maximum_flow(net,source,sink).flow_value)

keys = sorted(orbits(),key=lambda k:(max(k[0]+k[1],k[2]+k[3]),k))
stats = Counter()
failed = []
largest = {}
for key in keys:
    a,b,c,d,i,j = key
    radius = max(a+b,c+d)
    sizes,x,w,P,Q,R,add,old = data(key)
    u,v = conflicts(x[add],x[old],sizes)
    supply = int(w[add].sum())
    flow = hall(w[add],w[old],u,v)
    assert 0 <= flow <= supply
    genuine = (a+b > 0 and c+d > 0 and (a,b,c,d) != (i,j,i,j))
    stats[radius,genuine,'saturated' if flow == supply else 'deficient'] += 1
    if flow < supply:
        failed.append((supply-flow,key,supply,flow,len(add),len(old),len(u)))
    largest[radius] = max(largest.get(radius,(0,)),(supply,key,flow))
    if radius <= 2 and genuine:
        print("radius 2:",key,"supply",supply,"flow",flow)
print("orbit counts (exact radius, three distinct blocks, Hall result)",sorted(stats.items()))
print("largest supply by radius (supply,key,flow)",largest)
print("deficient count",len(failed),"ten largest (deficiency,key,supply,flow,#add,#old,#edges)")
for line in sorted(failed,reverse=True)[:10]:
    print(line)
```
