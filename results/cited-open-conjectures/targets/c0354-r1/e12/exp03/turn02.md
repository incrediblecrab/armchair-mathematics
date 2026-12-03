```python
from itertools import product
from functools import lru_cache
from math import comb, prod
import numpy as np
import networkx as nx

# Close the rank-32 cutoff: removing forced orbit j from a pair (i,j)
# leaves a feasible singleton-i family, so score(i,j) <= score(i) + w(j).
d = np.array((29, 1, 2, 1, 29), dtype=np.int16)
X = np.array(list(product(*(range(int(k)+1) for k in d))), dtype=np.int16)
W = np.array([prod(comb(int(k), int(v)) for k, v in zip(d, x)) for x in X],
             dtype=np.int64)
def ok(x, y):
    z = x+y-d
    return (np.maximum(z, 0).sum(axis=-1) >= 12) & (np.maximum(-z, 0).sum(axis=-1) >= 12)

a,b,c,e,f = X.T
A = (a+b >= 21) & (c+e+f <= 10)
B = (a+b+c >= 22) & (e+f <= 9)
C,L,R,O = [np.flatnonzero(g) for g in (A&B, A&~B, B&~A, ~(A|B)&ok(X,X))]
U = np.r_[C,L,R]
P = int(W[A].sum())
assert P == int(W[B].sum()) == 2470802868028531
M = ~ok(X[L,None,:], X[R])
_, il, gl = np.unique(M, axis=0, return_index=True, return_inverse=True)
_, ir, gr = np.unique(M.T, axis=0, return_index=True, return_inverse=True)
gl,gr = gl.ravel(),gr.ravel()
nl,nr = len(il),len(ir)
groups = np.r_[np.zeros(len(C),dtype=int),1+gl,1+nl+gr]
cross = M[np.ix_(il,ir)]
assert np.array_equal(cross[gl[:,None],gr], M)
graph = nx.DiGraph()
sink = nl+nr+1
for i,j in np.argwhere(cross):
    graph.add_edge(1+int(i),1+nl+int(j),capacity=P+1)
@lru_cache(None)
def cut(cap):
    for i,w in enumerate(cap[:nl],1):
        graph.add_edge(0,i,capacity=w)
    for j,w in enumerate(cap[nl:],nl+1):
        graph.add_edge(j,sink,capacity=w)
    val,(s,t) = nx.minimum_cut(graph,0,sink,capacity="capacity")
    keep = (0,)+tuple(i for i in range(1,sink)
                      if (i<=nl and i in s) or (i>nl and i in t))
    assert val == sum(cap[i-1] for i in range(1,sink) if i not in keep)
    return val,keep

live = np.array([ok(x,X[U]) for x in X[O]])
def score(F, witness=False):
    m = np.logical_and.reduce(live[list(F)],axis=0)
    mass = np.zeros(sink,dtype=np.int64)
    np.add.at(mass,groups[m],W[U[m]])
    cover,keep = cut(tuple(mass[1:].tolist()))
    value = int(W[O[list(F)]].sum())+int(mass.sum())-cover
    if witness:
        ids = np.sort(np.r_[O[list(F)],U[m & np.isin(groups,keep)]])
        assert len(np.unique(ids)) == len(ids) and int(W[ids].sum()) == value
        assert all(ok(x,X[ids[:k+1]]).all() for k,x in enumerate(X[ids]))
        print("verified forced profiles and retained orbit count:", X[O[list(F)]].tolist(),len(ids))
        if value>P:
            bits = np.zeros(len(X),dtype=np.uint8)
            bits[ids]=1
            print("lexicographic profile membership, little-bit-order hex:",
                  np.packbits(bits,bitorder="little").tobytes().hex())
    return value

s = np.array([score((i,)) for i in range(len(O))],dtype=np.int64)
w = W[O]
assert int(s.max()) == 1923992701529506
rank = np.lexsort((O,-s))
top = set(rank[:32].tolist())
incumbent = 1955255140537306
tested = eligible = tested_outside = 0
max_bound = max_outside_bound = -1
hits = []
for i in range(len(O)-1):
    js = np.flatnonzero(ok(X[O[i]],X[O[i+1:]]))+i+1
    if not len(js):
        continue
    eligible += len(js)
    bounds = np.minimum(s[i]+w[js],s[js]+w[i])
    max_bound = max(max_bound,int(bounds.max()))
    outside = np.array([i not in top or j not in top for j in js])
    if outside.any():
        max_outside_bound = max(max_outside_bound,int(bounds[outside].max()))
    for j in js[bounds>=incumbent].tolist():
        value = score((i,j))
        assert value <= min(s[i]+w[j],s[j]+w[i])
        tested += 1
        tested_outside += int(i not in top or j not in top)
        if value >= incumbent:
            hits.append((value,i,j))

assert hits
best = max(v for v,_,_ in hits)
winners = [(i,j) for v,i,j in hits if v==best]
print("largest outsider weight; singleton maximum plus largest weight:", int(w.max()),int(s.max()+w.max()))
print("compatible pairs; max two-singleton upper bound; max such bound outside shortlist:",
      eligible,max_bound,max_outside_bound)
print("bound >= previous best: pairs, of them outside shortlist:",tested,tested_outside)
print("all-pair optimum, deficit from P, multiplicity:",best,P-best,len(winners))
for F in winners[:4]:
    assert score(F,True)==best
```
