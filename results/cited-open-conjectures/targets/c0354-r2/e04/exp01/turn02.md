```python
from itertools import combinations_with_replacement
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

M = 170532508
def keys():
    t = sorted((a,b) for a in range(5) for b in range(5-a)
               if a+b and 14-a+b in (12,14,16))
    for (a,b),(c,d) in combinations_with_replacement(t,2):
        for i in range(min(a,c)+1):
            for j in range(min(b,d)+1):
                if (a,b,c,d) != (i,j,i,j):
                    yield a,b,c,d,i,j

def graph(key):
    a,b,c,d,i,j = key
    s0 = np.array([16-b-d+j,d-j,b-j,j,i,a-i,c-i,14-a-c+i])
    mask = np.flatnonzero(s0)
    s = s0[mask].astype(np.int8)
    x = np.indices(tuple(s+1),dtype=np.int8).reshape(len(s),-1).T
    w = np.ones(len(x),dtype=np.int64)
    for k,t in enumerate(s):
        w *= np.array([comb(int(t),v) for v in range(t+1)])[x[:,k]]
    rank = x.sum(axis=1)
    def member(bit):
        inside = (mask & bit) != 0
        h = sum(map(int,s[inside]))//2
        u = x[:,inside].sum(axis=1)
        return (u>=h+1) & (rank-u<=14-h)
    P,Q,R = map(member,(4,2,1))
    assert int(w[P].sum()) == M and int(w.sum()) == 1<<30
    A,O = np.flatnonzero(~P & (Q|R)),np.flatnonzero(P & ~(Q&R))
    def bad(I,J):
        out = np.empty((len(I),len(J)),bool)
        for l in range(0,len(I),64):
            ii = I[l:l+64]
            one = np.zeros((len(ii),len(J)),np.int8)
            for k,t in enumerate(s):
                v = x[ii,k,None]+x[J,k]-t
                one += np.maximum(v,0,out=v)
            out[l:l+len(ii)] = one < np.maximum(2,rank[ii,None]+rank[J]-28)
        return out
    B,C = bad(A,O),bad(A,A)
    assert not C.diagonal().any()
    # False twins are mutually compatible and can be selected together.
    def twins(adj,wt):
        _,rep,inv = np.unique(np.packbits(adj,axis=1),axis=0,
                              return_index=True,return_inverse=True)
        agg = np.zeros(len(rep),np.int64)
        np.add.at(agg,inv.ravel(),wt)
        return rep,agg
    ar,wa = twins(np.column_stack((B,C)),w[A])
    pr,wp = twins(B.T,w[O])
    return B[np.ix_(ar,pr)],C[np.ix_(ar,ar)],wa,wp

def cover(B,C,wa,wp):
    # A column consumes capacity at one old profile and covers either one
    # neighbor or two mutually conflicting neighbors. Single-addition slack
    # columns give an upper bound even when zero slack is impossible.
    na,no = B.shape
    olds,first,second = [],[],[]
    for k in range(no):
        v = np.flatnonzero(B[:,k])
        if not len(v):
            continue
        sub = C[np.ix_(v,v)]
        i,j = np.nonzero(np.triu(sub,1))
        single = v[~sub.any(axis=1)]
        olds.extend([k]*(len(i)+len(single)))
        first.extend(v[i]); first.extend(single)
        second.extend(v[j]); second.extend([-1]*len(single))
    o = np.asarray(olds,int)
    f = np.asarray(first,int)
    g = np.asarray(second,int)
    nc = len(o)
    cid = np.arange(nc)
    both = g>=0
    row = np.r_[na+o,f,g[both],np.arange(na)]
    col = np.r_[cid,cid,cid[both],nc+np.arange(na)]
    val = np.r_[np.ones(nc),-np.ones(nc+sum(both)+na)]
    mat = coo_matrix((val,(row,col)),shape=(na+no,nc+na)).tocsc()
    sol = linprog(np.r_[np.zeros(nc),np.ones(na)],A_ub=mat,
                  b_ub=np.r_[-wa,wp],bounds=(0,None),method="highs",
                  options={"time_limit":25})
    if not sol.success:
        return None,nc,sol.message
    # Check the proposed rational clique cover with integer arithmetic.
    # Retain all of P as the baseline budget; pay for old capacity overruns
    # and residual uncovered addition weights explicitly.
    D = 1<<20
    h = np.rint(np.maximum(0,sol.x[:nc])*D).astype(np.int64)
    used = np.zeros(no,np.int64); got = np.zeros(na,np.int64)
    np.add.at(used,o,h); np.add.at(got,f,h); np.add.at(got,g[both],h[both])
    excess = int(np.maximum(0,used-D*wp).sum()+np.maximum(0,D*wa-got).sum())
    return excess//D,nc,excess

def radius(k):
    return max(k[0]+k[1],k[2]+k[3])
def cells_volume(k):
    a,b,c,d,i,j=k
    return (17-b-d+j)*(d-j+1)*(b-j+1)*(j+1)*(i+1)*(a-i+1)*(c-i+1)*(15-a-c+i)

order = sorted(keys(),key=lambda k:(radius(k),cells_volume(k),k))
start = monotonic()
stats = Counter()
unresolved = []
largest = (0,)
for idx,k in enumerate(order):
    if monotonic()-start > 240:
        print("resume at index",idx,"of",len(order),flush=True)
        break
    B,C,wa,wp = graph(k)
    ub,nc,raw = cover(B,C,wa,wp)
    stats[radius(k), "certified" if ub==0 else "unresolved"] += 1
    if ub != 0:
        unresolved.append((k,ub,raw))
    largest = max(largest,(nc,k,B.shape,ub if ub is not None else -1))
    if radius(k)==2 or idx%10==0 or ub!=0:
        print(idx,k,"merged shape",B.shape,"columns",nc,
              "integer gain <=",ub,"scaled excess",raw,flush=True)
print("counts",sorted(stats.items()),"largest column count",largest)
print("unresolved",unresolved)
```
