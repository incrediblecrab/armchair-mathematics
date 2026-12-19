```python
from math import comb
from functools import lru_cache
import numpy as np
import networkx as nx

d = 17
layers = [(a,b) for a in range(5) for b in range(5) if a+b < 8]
high = [(3,4),(4,3)]
L = lambda m,r: sum(comb(m,i) for i in range(r+1))
def K(m,t):
    if t == 0:
        return 1 << m
    r,e = divmod(m-t,2)
    return (1 << e)*L(t+2*r,r)
@lru_cache(None)
def product(n,p,q):
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

S = np.arange(1<<d,dtype=np.int32)
J = np.arange(d+1,dtype=np.int8)
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j]+((S>>j)&1)
rank = P[:,-1].copy()
peak = (2*P-J).max(axis=1)
def members(a,b):
    return np.flatnonzero(peak >= np.maximum(2*a,2*rank+2*b-d))
V = [(int(x),a,b) for a,b in high for x in members(a,b)]
G = nx.Graph()
G.add_nodes_from(range(len(V)))
Z = np.empty((len(V),len(S)),dtype=np.int8)
for i,(x,a,b) in enumerate(V):
    Z[i] = (P+P[x]-J).max(axis=1)
    for k,(y,c,e) in enumerate(V[:i]):
        if Z[i,y] >= max(a+c,int(rank[x])+int(rank[y])+b+e-d):
            G.add_edge(i,k)
Q = sorted(tuple(sorted(t)) for t in nx.find_cliques(G))
parts = [[np.array([i for i in t if V[i][1:]==h],dtype=int) for h in high] for t in Q]
N = [max(len(t[k]) for t in parts)+1 for k in range(2)]
print("high vertices, maximal cliques, individual maxima:",len(V),len(Q),[i-1 for i in N],flush=True)

# For fixed maximal high clique Q, a low vertex can participate only if its
# compatible neighbors in Q meet both quotas. Count these vertices exactly.
# The resulting pool is an upper bound, not a simultaneous low clique.
dims = (len(Q),len(layers),*N)
cap = np.zeros(dims,dtype=np.int32)
outside = np.zeros(dims,dtype=np.int32)
vmask = np.array([x for x,a,b in V])
aH = np.array([a for x,a,b in V],dtype=np.int8)[:,None]
bH = np.array([b for x,a,b in V],dtype=np.int8)[:,None]
rankH = rank[vmask,None]
def cumulative(ids):
    h = np.bincount(ids,minlength=N[0]*N[1]).reshape(N)
    return h[::-1,::-1].cumsum(axis=0).cumsum(axis=1)[::-1,::-1]
for l,(a,b) in enumerate(layers):
    ys = members(a,b)
    ok = (Z[:,ys] >= aH+a) & (Z[:,ys] >= rankH+rank[ys]+bH+b-d)
    out = (P[ys,8] < a+4) | (rank[ys]-P[ys,9] > 4-b)
    for t,(left,right) in enumerate(parts):
        us = ok[left].sum(axis=0,dtype=np.int32)
        vs = ok[right].sum(axis=0,dtype=np.int32)
        enc = us*N[1]+vs
        if (a,b) in high:
            ids = left if (a,b)==high[0] else right
            ix = np.searchsorted(ys,vmask[ids])
            cap[t,l] = cumulative(enc[ix])
            outside[t,l] = cumulative(enc[ix[out[ix]]])
        else:
            cap[t,l] = cumulative(enc)
            outside[t,l] = cumulative(enc[out])

def frontier(A):
    return [(u,v) for u,v in np.argwhere(A)
            if (u+1==N[0] or not A[u+1,v]) and (v+1==N[1] or not A[u,v+1])]
print("attainable (C34,C43) frontier:",
      frontier(np.any(cap[:,layers.index(high[0])] > 0,axis=0) |
               np.any(cap[:,layers.index(high[1])] > 0,axis=0)),flush=True)
can_out = outside.any(axis=1)
print("attainable high-demand frontier with at least one outsider:",
      frontier(can_out.any(axis=0)),flush=True)

# Unconditional bounds using smaller-slack optima from the research log.
H = np.array([product(d,2*a,2*b) for a,b in layers])
w = np.array([comb(4,a)*comb(4,b) for a,b in layers])
B = product(25,4,4)
Hwinner = H.copy()
Hwinner[layers.index((3,3))] = min(147,Hwinner[layers.index((3,3))])
wbound = (np.minimum(cap,Hwinner[None,:,None,None])*w[None,:,None,None]).sum(axis=1)
wbound = np.where(can_out,wbound,-1).max(axis=0)
print("maximal quota pairs where separate conditional layer bounds still allow B+1:",
      frontier(wbound>B),flush=True)
print("conditional winner weight bounds (u,v,upper; -1 means no outsider):",
      [(u,v,int(wbound[u,v])) for u,v in [(0,0),(10,10),(12,12),(15,15),(18,18),(18,0),(0,18)]],
      flush=True)

# Generate near-product integer winners with C33 <= 147. Only the candidate
# generator uses product lower bounds as strengthened slice RHSs.
base = np.array([2*L(8,4-a)*L(8,4-b) for a,b in layers])
base[layers.index((3,3))] = 147
rows, rhs = [], []
for i in range(5):
    for j in range(5):
        if i+j==0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                rows.append([comb(4-i,a-u)*comb(4-j,b-v) if 0<=a-u<=4-i and 0<=b-v<=4-j else 0
                             for a,b in layers])
                rhs.append(product(25-i-j,4-i+2*u,4-j+2*v))
rows,rhs = np.array(rows),np.array(rhs)
assert len(rhs)==224

# Shrink an infeasible conjunction by dropping or lowering demands. The
# certificate is max_Q(pool size); it does not rely on any conjectured RHS.
paircap = cap.max(axis=0)
def minimal_triple(l,u,v,k):
    for i in range(u+1):
        for j in range(v+1):
            if paircap[l,i,j] < k and (i==0 or paircap[l,i-1,j]>=k) and (j==0 or paircap[l,i,j-1]>=k):
                return (i,j,int(paircap[l,i,j])+1)
    raise AssertionError
h0,h1 = [layers.index(h) for h in high]
stats = dict()
examples = {}
for u in range(19):
    for v in range(19):
        for l,key in enumerate(layers):
            if l in (h0,h1) or key==(3,3):
                continue
            x = base.copy()
            x[h0],x[h1] = u,v
            x[l] += (B+1-int(w@x)+int(w[l])-1)//int(w[l])
            if np.any(x>Hwinner) or np.any(rows@x>rhs):
                continue
            assert w@x>B
            if paircap[l,u,v]<x[l]:
                cut = minimal_triple(l,u,v,int(x[l]))
                genuine = paircap[l,u,0]>=x[l] and paircap[l,0,v]>=x[l]
                tag = "joint-pool-only" if genuine else "one-high pool cut"
            else:
                viable_Q = np.all(cap[:,:,u,v]>=x[None,:],axis=1)
                if not viable_Q.any():
                    tag = "no common maximal high clique"; cut = None
                elif not np.any(viable_Q & can_out[:,u,v]):
                    tag = "confined to product"; cut = None
                else:
                    tag = "unresolved"; cut = None
            stats[tag] = stats.get(tag,0)+1
            if tag not in examples or (u+v,u,v)>(examples[tag][0]+examples[tag][1],*examples[tag][:2]):
                examples[tag] = (u,v,key,int(x[l]),int(w@x),cut)
print("strengthened-cut candidates by status:",stats,flush=True)
print("examples (C34,C43,incremented layer,its count,weight,shrunken cut):",examples,flush=True)
for key in [(4,0),(0,4),(2,2),(1,1),(0,0)]:
    l = layers.index(key)
    print("layer",key,"pool bounds for (18,0),(0,18),(18,18),(12,12),(0,0):",
          [int(paircap[l,u,v]) for u,v in [(18,0),(0,18),(18,18),(12,12),(0,0)]])
```
