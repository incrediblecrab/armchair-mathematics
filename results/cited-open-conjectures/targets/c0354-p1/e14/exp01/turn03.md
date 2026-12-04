```python
from math import comb
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
import networkx as nx

d = 17
layers = [(a,b) for a in range(5) for b in range(5) if a+b < 8]
hkey = (3,3)
hi = layers.index(hkey)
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
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j] + ((S>>j)&1)
rank = P[:,-1].copy()
peak = (2*P-np.arange(d+1,dtype=np.int8)).max(axis=1)
def members(a,b):
    return S[peak >= np.maximum(2*a,2*rank+2*b-d)]
def inside(ys,a,b):
    return (P[ys,8]>=4+a) & (rank[ys]-P[ys,9]<=4-b)
hs = members(*hkey)
def neighbors(ys,a,b):
    # A witness has j >= 3+a and d-j >= 3+b: the first follows
    # from prefix ones, the second from suffix zeros.
    first,last = 3+a,d-3-b
    need = np.maximum(3+a,rank[ys,None]+rank[hs]+b+3-d)
    ok = np.zeros(need.shape,dtype=bool)
    for j in range(first,last+1):
        ok |= P[ys,j,None]+P[hs,j]-j >= need
    return ok
def masks(ok):
    return [int.from_bytes(row.tobytes(),"little")
            for row in np.packbits(ok,axis=1,bitorder="little")]

# Exact maximal cliques within layer 33, quotienting only true twins.
closed = masks(neighbors(hs,3,3))
classes = {}
for i,m in enumerate(closed):
    assert (m>>i)&1
    classes[m] = classes.get(m,0) | (1<<i)
twins = list(classes.items())
G = nx.Graph()
G.add_nodes_from(range(len(twins)))
for i,(m,g) in enumerate(twins):
    for j,(n,k) in enumerate(twins[:i]):
        if m & k:
            assert (m&k)==k and (n&g)==g
            G.add_edge(i,j)
Qs = [sum(twins[i][1] for i in Q) for Q in nx.find_cliques(G)]
print("33 raw traces, true-twin classes, maximal cliques, size histogram:",
      len(hs),len(twins),len(Qs),sorted(Counter(q.bit_count() for q in Qs).items()),flush=True)

# For each trace in each layer store its exact 33-neighborhood, with
# multiplicity. First/last blocks can be grouped because of the witness range.
profiles, outs = [], []
for a,b in layers:
    ys = members(a,b)
    f,g = a+3,b+3
    mid = (ys>>f) & ((1<<(d-f-g))-1)
    code = (mid*18+P[ys,f])*18+(rank[ys]-P[ys,d-g])
    ix,n = np.unique(code,return_index=True,return_counts=True)[1:]
    reps = ys[ix]
    isout = ~inside(reps,a,b)
    pp,oo = Counter(),Counter()
    for k in range(0,len(reps),256):
        for j,m in enumerate(masks(neighbors(reps[k:k+256],a,b)),k):
            pp[m] += int(n[j])
            if isout[j]:
                oo[m] += int(n[j])
    assert sum(pp.values())==len(ys) and sum(oo.values())==int((~inside(ys,a,b)).sum())
    profiles.append(pp)
    outs.append(oo)

def maximal(ms):
    ans = []
    for m in sorted(set(ms),key=lambda x:-x.bit_count()):
        if not any((m&n)==m for n in ans):
            ans.append(m)
    return ans

h = 147
largeQ = [q for q in Qs if q.bit_count()>=h]
allout = set().union(*(set(o) for o in outs))
anch = {m:[q&m for q in largeQ if (q&m).bit_count()>=h] for m in allout}
Ds = maximal(x for v in anch.values() for x in v)
print("outsider profiles; max attainable C33 with outsider; inclusion-maximal anchor masks at 147:",
      len(allout),max((q&m).bit_count() for m in allout for q in Qs),
      len(Ds),Counter(x.bit_count() for x in Ds),flush=True)

w = np.array([comb(4,a)*comb(4,b) for a,b in layers],dtype=np.int64)
H = np.array([product(d,2*a,2*b) for a,b in layers],dtype=np.int64)
base = np.array([2*L(8,4-a)*L(8,4-b) for a,b in layers])
B = product(25,4,4)
@lru_cache(None)
def pool(D,k,h):
    if k==hi:
        return D.bit_count()
    if D.bit_count()==h:
        return sum(n for m,n in profiles[k].items() if (D&m)==D)
    return sum(n for m,n in profiles[k].items() if (D&m).bit_count()>=h)

def demand_rows(h):
    rows = []
    for D in Ds:
        row = np.minimum(H,[pool(D,k,h) for k in range(len(layers))])
        row[hi] = min(row[hi],147)
        rows.append(row)
    return np.array(rows)
caps = demand_rows(h)
print("weight upper bounds for the outsider branches (first ten largest):",
      sorted((int(v) for v in caps@w),reverse=True)[:10],
      "B:",B,flush=True)

# Reusable two-layer conflict: if the low count exceeds its product
# layer count it contains an outsider IN THAT NAMED LAYER. Enumerate
# only those anchors, with no restriction on any other layer.
pure = []
for k,key in enumerate(layers):
    if k==hi:
        pure.append(162)
        continue
    seeds = maximal(D for m in outs[k] for D in anch[m])
    ub = max([int(base[k])]+[pool(D,k,h) for D in seeds])
    pure.append(ub)
print("C33>=147 implies these two-layer upper bounds (layer,cap,product count):",
      [(key,v,int(base[k])) for k,(key,v) in enumerate(zip(layers,pure)) if k!=hi],
      flush=True)

A,R = [],[]
for i in range(5):
    for j in range(5):
        if i+j==0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                A.append([comb(4-i,a-u)*comb(4-j,b-v) if 0<=a-u<=4-i and 0<=b-v<=4-j else 0
                          for a,b in layers])
                R.append(product(25-i-j,4-i+2*u,4-j+2*v))
A,R = np.array(A),np.array(R)
h0,h1 = layers.index((3,4)),layers.index((4,3))
stats = Counter()
ex = {}
for u in range(19):
    for v in range(19):
        for k,key in enumerate(layers):
            if k in (hi,h0,h1):
                continue
            x = base.copy()
            x[hi],x[h0],x[h1] = h,u,v
            x[k] += (B+1-int(w@x)+int(w[k])-1)//int(w[k])
            if np.any(x>H) or np.any(A@x>R):
                continue
            assert int(w@x)>B
            if x[k]>pure[k]:
                tag = "two named layers suffice"
            elif not np.any((caps>=x).all(axis=1)):
                tag = "joint demands impossible with outsider"
            else:
                tag = "unresolved"
            stats[tag] += 1
            ex.setdefault(tag,(u,v,key,int(x[k]),int(w@x)))
print("near-product candidate results, examples:",dict(stats),ex,flush=True)

# Shrink the two named demands for the previously surviving example.
# With C04>=633 an outsider is forced in layer 04, independently of p,q.
k = layers.index((0,4))
goal = 633
end = monotonic()+65
for t in range(147,99,-1):
    if monotonic()>end:
        print("stopped threshold sweep before",t,flush=True)
        break
    ms = maximal(z for m in outs[k] for q in Qs
                 if q.bit_count()>=t and (z:=q&m).bit_count()>=t)
    cap = max([int(base[k])]+[pool(D,k,t) for D in ms])
    print("C33 demand, 04-anchor masks, certified C04 bound:",t,len(ms),cap,flush=True)
    if cap>=goal:
        break
```
