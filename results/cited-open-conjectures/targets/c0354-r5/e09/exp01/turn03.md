```python
from math import comb
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
def elapsed():
    return round(time.monotonic()-start, 2)

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def members(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

@lru_cache(None)
def L(p,i):
    return sum(comb(p+2*i,k) for k in range(i+1))

@lru_cache(None)
def M(p,q):
    return max(L(p,i)*L(q,5-i) for i in range(6))

G = sorted((u,c) for u in range(5) for c in range(5-u))
@lru_cache(None)
def weights(p,q):
    return np.array([comb(p,u)*comb(q,c) for u,c in G], dtype=np.int64)

pc = np.array([m.bit_count() for m in range(1024)], dtype=np.int8)
pref = np.array([pc[np.arange(1024)&((1<<k)-1)] for k in range(11)])
D = np.zeros((1024,1024),dtype=np.int8)
for k,row in enumerate(pref):
    np.maximum(D,row[:,None]+row-k,out=D)
T = sorted((u,w,c) for u in range(6) for c in range(6-u) for w in range(1024)
           if D[w,w]>=max(2*u,2*c+2*int(pc[w])-10))
u,w,c = np.asarray(T,dtype=np.int16).T
j = pc[w]+c-u
esc = np.stack([pref[2*i,w]-u<i+np.maximum(0,j-5) for i in range(6)])
conf = D[w[:,None],w] < np.maximum(u[:,None]+u,(pc[w]+c)[:,None]+pc[w]+c-10)
assert np.array_equal(conf,conf.T) and not conf.diagonal().any()
for i in range(6):
    a = T.index((i,(1<<(2*i))-1,5-i))
    assert np.all(conf[a] | ~esc[i])
idx = np.flatnonzero(u+c<5)
assert len(idx)+6==len(T)
gid0 = np.array([G.index((T[v][0],T[v][2])) for v in idx])
c0 = conf[np.ix_(idx,idx)]
w0 = weights(5,5)[gid0]
deg = c0@w0
ord0 = sorted(range(len(idx)),key=lambda t:(int(deg[t]),-int(w0[t]),T[idx[t]]))
idx = idx[ord0]
T = [T[v] for v in idx]
gid = gid0[ord0]
conf = conf[np.ix_(idx,idx)]
del c0
ad = [bits(r) for r in conf]
grp = [bits(gid==k) for k in range(len(G))]
full = (1<<len(T))-1
j,esc = j[idx],esc[:,idx]
escbit = [sum(int(esc[i,v])<<i for i in range(6)) for v in range(len(T))]
out = [[bits(esc[i] & (j==h)) for h in range(11)] for i in range(6)]
index = {t:v for v,t in enumerate(T)}
def gate(i,h):
    x = min(2*i,h,i+max(0,h-5)-1)
    y = min(h-x,10-2*i)
    return index.get((max(0,-x), (1<<max(0,x))-1 | (((1<<y)-1)<<(2*i)), h-x-y),-1)
gates = [[gate(i,h) for h in range(11)] for i in range(6)]
for i in range(6):
    for h,v in enumerate(gates[i]):
        if out[i][h]:
            assert v>=0 and out[i][h]>>v&1

def unitvec(A):
    vec = []
    for group in grp:
        S = A&group
        count = 0
        while S:
            avail = S
            while avail:
                b = avail&-avail
                S ^= b
                avail &= ad[b.bit_length()-1]
            count += 1
        vec.append(count)
    return vec

pairs = [(p,q) for p in range(2,179) for q in range(p,357-p)]
W = np.array([weights(p,q) for p,q in pairs])
cap = np.array([M(p,q) for p,q in pairs],dtype=np.int64)
uvroot = unitvec(full)
opened = np.flatnonzero(W@uvroot>cap)
assert len(opened)==1181
print("root",len(pairs),len(opened),uvroot,"seconds",elapsed(),flush=True)

leaves = []
stats = Counter()
samples = {}
def tree(A,E,ids,path):
    stats["tree nodes"] += 1
    rv = [(g&A).bit_count() for g in grp]
    bad = ids[W[ids]@rv>cap[ids]]
    stats["raw closures"] += len(ids)-len(bad)
    if not len(bad):
        return
    vec = unitvec(A) if path else uvroot
    rem = bad[W[bad]@vec>cap[bad]]
    stats["unit closures"] += len(bad)-len(rem)
    if len(bad)>len(rem) and "unit" not in samples:
        t = int(bad[np.flatnonzero(W[bad]@vec<=cap[bad])[0]])
        samples["unit"] = (path,pairs[t],rv,vec,int(W[t]@vec),int(cap[t]))
    if not len(rem):
        return
    if E==63:
        leaves.append((path,A,rem))
        return
    i = next(i for i in (2,3,1,4,0,5) if not E>>i&1)
    for h,g in enumerate(gates[i]):
        if g>=0 and A>>g&1:
            tree(A&~ad[g],E|escbit[g],rem,path+((i,h),))
        A &= ~out[i][h]

tree(full,0,opened,())
res = Counter(int(t) for _,_,ids in leaves for t in ids)
print("shared gate tree",dict(stats),"residual leaves",len(leaves),
      "residual branch-pairs",sum(res.values()),"distinct pairs",len(res),
      "distinct available masks",len({A for _,A,_ in leaves}),"seconds",elapsed(),
      "\nsample [path,pair,raw vector,unit vector,cost,M]",samples,flush=True)
print("residual by first rank offset",
      [(h,sum(len(ids) for path,A,ids in leaves if path[0][1]==h)) for h in range(11)],
      "most branches",[(pairs[t],v) for t,v in res.most_common(10)],flush=True)

# Contract equal conflict neighborhoods in the induced leaf graph. Such types
# never conflict with each other, and every edge between classes is complete.
def quotient(A):
    classes = {}
    for v in members(A):
        classes.setdefault(A&ad[v],[]).append(v)
    classes = list(classes.values())
    reps = [C[0] for C in classes]
    adj = [bits(row) for row in conf[np.ix_(reps,reps)]]
    H = np.array([np.bincount(gid[C],minlength=len(G)) for C in classes],dtype=np.int64)
    return classes,adj,H

def greedy(S,adj,wt,limit):
    r = wt.copy()
    charges = []
    cost = 0
    while S:
        A = S
        C = []
        while A:
            v = (A&-A).bit_length()-1
            C.append(v)
            A &= adj[v]
        d = min(r[v] for v in C)
        cost += d
        if cost>limit:
            return None
        charges.append(d)
        for v in C:
            r[v] -= d
            if not r[v]:
                S ^= 1<<v
    return cost,charges

def win(p,q,ts):
    for u,w,c in ts:
        for v,z,d in ts:
            assert max(0,p-u-v)+(w&z).bit_count()+max(0,c+d-q)>=p
            assert max(0,u+v-p)+10-(w|z).bit_count()+max(0,q-c-d)>=q
    total = sum(comb(p,u)*comb(q,c) for u,w,c in ts)
    assert total>M(p,q)
    print("WIN",p,q,total,M(p,q),"type list",ts,flush=True)
    raise SystemExit

class Budget(Exception):
    pass

rectstat = Counter()
first_records = []
maxproof = None
def close_leaf(path,A,ids):
    global maxproof
    classes,adj,H = quotient(A)
    def rect(ids):
        global maxproof
        if time.monotonic()-start>267:
            raise Budget
        ps = [pairs[t][0] for t in ids]
        qs = [pairs[t][1] for t in ids]
        p0,p1,q0,q1 = min(ps),max(ps),min(qs),max(qs)
        limit = M(p0,q0)
        wt = (H@weights(p1,q1)).tolist()
        S = sum(1<<v for v,x in enumerate(wt) if x)
        cv = greedy(S,adj,wt,limit)
        if cv is not None:
            cost,ds = cv
            rectstat["rectangle covers"] += 1
            rectstat["branch-pairs by rectangle cover"] += len(ids)
            rec = (path,(p0,p1,q0,q1),len(ids),len(classes),cost,limit,len(ds),
                   sorted(Counter(ds).items()))
            if len(first_records)<2:
                first_records.append(rec)
            if maxproof is None or maxproof[2]<len(ids):
                maxproof = rec
            return
        if len(ids)>1:
            axis = 0 if p1-p0>=q1-q0 else 1
            mid = (p0+p1)//2 if axis==0 else (q0+q1)//2
            left = [t for t in ids if pairs[t][axis]<=mid]
            right = [t for t in ids if pairs[t][axis]>mid]
            assert left and right
            rectstat["rectangle subdivisions"] += 1
            rect(left)
            rect(right)
            return
        rectstat["exact singleton searches"] += 1
        def exact(B):
            if time.monotonic()-start>267:
                raise Budget
            rectstat["binary search nodes"] += 1
            if sum(wt[v] for v in members(B))<=limit or greedy(B,adj,wt,limit) is not None:
                return
            v = max(members(B),key=lambda v:wt[v]*(B&adj[v]).bit_count())
            if not B&adj[v]:
                ts = [T[x] for z in members(B) for x in classes[z]
                      if weights(p0,q0)[gid[x]]]
                win(p0,q0,ts)
            exact(B&~adj[v])
            exact(B^(1<<v))
        exact(S)
    rect(list(map(int,ids)))

done = 0
try:
    for path,A,ids in leaves:
        close_leaf(path,A,ids)
        done += 1
except Budget:
    print("time budget at leaf",done,flush=True)
left = Counter(int(t) for _,_,ids in leaves[done:] for t in ids)
print("fully processed leaves",done,"of",len(leaves),"rectangle stats",dict(rectstat),
      "seconds",elapsed(),flush=True)
print("first rectangle records [path,(p0,p1,q0,q1),#pairs,#classes,cost,M0,#charges,histogram]",
      first_records,"largest rectangle record",maxproof,flush=True)
print("certified finite pairs",len(pairs)-len(left),"uncertified",len(left),
      "remaining branch-pairs",sum(left.values()),"max remaining N",
      max((sum(pairs[t]) for t in left),default=None),
      "max remaining q",max((pairs[t][1] for t in left),default=None),
      "uncertified list" if len(left)<=100 else "first 20",
      sorted(pairs[t] for t in left)[:100 if len(left)<=100 else 20],flush=True)
```
