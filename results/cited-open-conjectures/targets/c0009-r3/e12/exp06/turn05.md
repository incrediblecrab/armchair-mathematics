```python
from itertools import permutations, combinations
from math import factorial
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 257
a, t = 54, 12
red = np.array([[not 4 <= abs(i-j) <= 7 for j in range(11)] for i in range(11)])
A, B, C = tuple(range(4)), tuple(range(4,7)), tuple(range(7,11))
assert np.array_equal(red,red[::-1,::-1])

def words(s):
    # The two distinguishable runs per site have weights 5 and 7.
    token = np.array(list(permutations(range(2*len(s)))),dtype=np.int8)
    site = np.array(s,dtype=np.int8)[token//2]
    wt = 5+2*(token%2)
    return site,wt,np.stack([np.repeat(p,z) for p,z in zip(site,wt)])

def score(w, adj=None):
    n = w.shape[1]
    L = np.ones_like(w,dtype=np.uint8)
    R = np.ones_like(L)
    for d in range(1,n):
        if adj is None:
            v = np.abs(w[:,:-d]-w[:,d:])
            ok = (v<4)|(v>7)
        else:
            ok = adj[w[:,:-d],w[:,d:]]
        f,r = (1+R[:,d:])*ok,(1+L[:,:-d])*ok
        np.maximum(L[:,:-d],f,out=L[:,:-d])
        np.maximum(R[:,d:],r,out=R[:,d:])
    return np.maximum(L.max(axis=1),R.max(axis=1))

def subsets(s):
    return [x for k in range(1,len(s)+1) for x in combinations(s,k)]

sa,wa,X = words(A)
sb,wb,Y = words(B)
# Full-order reflection plus x -> 10-x makes the right packet another
# copy of the left-packet search, even if the middle is not symmetric.
Z = (10-X[:,::-1]).copy()
xy0 = len(X)*len(Y)
total = len(X)**2*len(Y)
print("5+7 three-packet layouts before pruning:",total,flush=True)

# If a prefix of h vertices in the outer 48-clique has g members of S,
# k=min(g, common-neighbor supply to its right) pairs can be followed
# by ALL 48-h remaining clique vertices. Start at the high endpoint;
# the kth low endpoint connects directly to the greatest remaining one.
def one_side(w,sites,other):
    alive = np.arange(len(w))
    h = np.arange(1,w.shape[1]+1)
    for S in subsets(sites):
        cap = t*sum(all(red[i,j] for i in S) for j in other)
        if not cap: continue
        cnt = np.cumsum(np.isin(w[alive],S),axis=1)
        good = (w.shape[1]-h+2*np.minimum(cnt,cap)).max(axis=1)<a
        alive = alive[good]
    return alive
ix = one_side(X,A,B+C)
print("outer orders surviving prefix certificates:",len(ix),"of",len(X),flush=True)

def model(sites,groups,where):
    # Shrink each other packet to ANY selected set of its residue
    # classes. Regard its selected vertices as a clique with only
    # common red neighbors. This is a red subgraph in every ordering.
    adj = np.zeros((13,13),dtype=bool)
    adj[:11,:11] = red
    for v,g in enumerate(groups,11):
        adj[v,:11] = adj[:11,v] = red[list(g)].all(axis=0)
        adj[v,v] = True
    adj[11,12] = adj[12,11] = red[np.ix_(*groups)].all()
    key = (tuple(len(g) for g in groups),
           tuple(adj[11,list(sites)]),tuple(adj[12,list(sites)]),adj[11,12])
    return key,adj

def pool_filter(w,alive,sites,others,where,stop):
    candidates = {}
    for g in subsets(others[0]):
        for h in subsets(others[1]):
            key,adj = model(sites,(g,h),where)
            candidates[key] = (len(g)*t,len(h)*t,adj)
    # Discard certificates contained in another guaranteed subgraph.
    keys = list(candidates)
    def dominates(k,l):
        return (all(x>=y for x,y in zip(k[0],l[0])) and
                all(x>=y for x,y in zip(k[1]+k[2]+(k[3],),l[1]+l[2]+(l[3],))))
    keys = [k for k in keys if not any(j!=k and dominates(j,k) for j in candidates)]
    configs = [candidates[k] for k in keys]
    def make(q,config):
        p,r,adj = config
        u = np.full((len(q),p),11,dtype=np.int8)
        v = np.full((len(q),r),12,dtype=np.int8)
        return np.concatenate((q,u,v) if where=="left" else (u,q,v),axis=1)
    sample = w[alive[np.linspace(0,len(alive)-1,min(48,len(alive)),dtype=int)]]
    configs.sort(key=lambda c:-int((score(make(sample,c),c[2])>=a).sum()))
    done = 0
    for config in configs:
        if monotonic()>stop or len(alive)==0: break
        kept = []
        for j in range(0,len(alive),512):
            idx = alive[j:j+512]
            sc = score(make(w[idx],config),config[2])
            kept.append(idx[sc<a])
        alive = np.concatenate(kept)
        done += 1
    print(where,"universal pool tests",done,"of",len(configs),"surviving orders",len(alive),flush=True)
    return alive

iy = pool_filter(Y,np.arange(len(Y)),B,(A,C),"middle",start+43)
if len(ix) and len(iy):
    ix = pool_filter(X,ix,A,(B,C),"left",start+95)
print("after packet-independent filters, rigorous upper bound on viable layouts:",
      len(ix)**2*len(iy),flush=True)

# For the surviving packet orders, check exact two-packet subwords.
# The resulting boolean matrices form a tripartite join, not a random
# search. A time cap leaves unchecked pairs alive, never excluded.
def pairs(u,ui,v,vi,stop):
    keep = np.ones((len(ui),len(vi)),dtype=bool)
    allpairs = keep.size
    checked = 0
    if allpairs:
        for j in range(0,allpairs,512):
            if monotonic()>stop: break
            pos = np.arange(j,min(j+512,allpairs))
            x,y = np.divmod(pos,len(vi))
            sc = score(np.concatenate((u[ui[x]],v[vi[y]]),axis=1))
            keep[x,y] = sc<a
            checked += len(pos)
    print("pair scan",checked,"of",allpairs,"definitely rejected",int((~keep).sum()),flush=True)
    return keep

if len(ix) and len(iy):
    ab = pairs(X,ix,Y,iy,start+137)
    # BC is exactly the same two-packet test as AB by reflection.
    index = {row.tobytes():j for j,row in enumerate(Y[iy])}
    bc = np.ones((len(iy),len(ix)),dtype=bool)
    for j,w in enumerate(Y[iy]):
        k = index.get((10-w[::-1]).tobytes())
        if k is not None:
            bc[j] = ab[:,k]
    ac = pairs(X,ix,Z,ix,start+180)
    still = 0
    for j in range(len(iy)):
        still += int(ac[np.ix_(ab[:,j],bc[j])].sum())
    print("after all pair exclusions remaining",still,"of",total,flush=True)

    # Complete the join when feasible. For every successful avoidance
    # test print the expanded object; no extrapolation from a sample.
    checked = 0
    best = 255
    example = None
    finished = True
    for j in range(len(iy)):
        if monotonic()>deadline:
            finished = False
            break
        xx,zz = np.nonzero(ac & ab[:,j,None] & bc[j,None,:])
        for h in range(0,len(xx),512):
            if monotonic()>deadline:
                finished = False
                break
            u,v = ix[xx[h:h+512]],ix[zz[h:h+512]]
            w = np.concatenate((X[u],np.broadcast_to(Y[iy[j]],(len(u),36)),Z[v]),axis=1)
            sc = score(w)
            k = int(sc.argmin())
            if int(sc[k])<best:
                best,example = int(sc[k]),w[k].tolist()
            checked += len(w)
            if best<a: break
        if not finished or best<a: break
    print("full join checked",checked,"of",still,"minimum among checked",best if checked else None,
          "unresolved",still-checked,flush=True)
    if example is not None:
        from itertools import groupby
        print("best full layout as (label,weight):",
              [(x,len(list(g))) for x,g in groupby(example)],flush=True)
else:
    print("ALL layouts excluded, without evaluating any three-packet word",flush=True)

# At tight (67,3), use the same one-side obstruction on completely
# arbitrary packet interiors, conditioned only on the prefix of A.
# Find exactly which initial k-run label/weight patterns can still
# pass the common-neighbor tests for the 7+8 and the 6+9 splits.
for lo in (5,6,7):
    ntested = nleft = 0
    for p in permutations(range(8),3):
        sites = np.array(p)//2
        weights = np.where(np.array(p)%2,15-lo,lo)
        prefix = np.repeat(sites,weights)
        ntested += 1
        for S in subsets(A):
            cap = 15*sum(all(red[i,j] for i in S) for j in B+C)
            g = np.cumsum(np.isin(prefix,S))
            if np.any(60-np.arange(1,len(prefix)+1)+2*np.minimum(g,cap)>=67):
                break
        else: nleft += 1
    print("(67,3) split",(lo,15-lo),"three-run outer prefixes passing",nleft,"of",ntested,flush=True)
```
