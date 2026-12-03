```python
from functools import cache, lru_cache
from collections import Counter
from time import monotonic

# Reduction for a putative counterexample with at least two bags:
# For a deleted edge xy from an independent bag B to its neighborhood,
# an augmenting set contains x,y. If it contains i vertices of B and j
# neighbors of B, it contains K_{i,j}-xy, so i+j<=4. Replacing those
# i+j vertices by all of B gives a valid undeleted set if |B|>=4.
#
# Clique sizes >=3 have identical undeleted and one-deletion profiles:
# at most two can be selected, or three after an internal deletion.
# Reduce them to size 3, leaving one at 4 if necessary for parity.
# Each removal preserves R, s, and saturation. There are no isolates in F.
# Every edge of the forbidden join lies in a K_{s+2}; thus deg_G(v)>=s,
# and equality would make all s neighbors universal. Hence Delta(F)<=m-2.
# Removing one clique vertex loses at most m-2 edges, whereas the real
# threshold T(m)=(m*m-2*m-3)/2 decreases by m-3/2. Strictness persists.
#
# Reduced Delta<=9. For vertex cover number t, R<=alpha+2 implies
# m>=t+1. Thus t*t-4 < 2e <= 18t, giving t<=18, matching included.

alphabet = (1, 2, -2, 3, -3, -4)
limit = 18
def extend_cover(t, diff, b):
    d = max(0, (b if b > 0 else 1) - diff)
    return t + abs(b) - d, d
def newedges(prev, b):
    return prev*abs(b) + (b*(b+1)//2 if b<0 else 0)

@cache
def future(t, diff, prev, used4):
    # Upper bound on 2*(future edges) - (final cover number)^2 + 4.
    # Appending h matching edges at a stop contributes 2h-(t+h)^2+4.
    v = 4-t*t+(t==0)
    for b in alphabet:
        if b==-4 and used4:
            continue
        nt, nd = extend_cover(t,diff,b)
        if nt<=limit:
            v = max(v, 2*newedges(prev,b) + future(nt,nd,abs(b),used4 or b==-4))
    return v

states = []
idx = {}
def sid(b,edges):
    key = b, edges
    if key not in idx:
        idx[key] = len(states)
        states.append(key)
    return idx[key]

start = ((sid(0,()),0),)
allowed = {(),(1,1),(1,1,2),(1,1,1,1),(1,1,2,2)}

@cache
def trans(st,c,clique,ex):
    b,old = states[st]
    edges = [(i+c,j+c) for i,j in old]
    if clique:
        edges.extend((i,j) for i in range(c) for j in range(i+1,c)
                     if not (ex==1 and (i,j)==(0,1)))
    edges.extend((i,c+j) for i in range(c) for j in range(b)
                 if not (ex==2 and i==j==0))
    if len(edges)>3:
        return -1
    deg = Counter(i for e in edges for i in e)
    if tuple(sorted(deg.values())) not in allowed:
        return -1
    labels = list(range(c))+sorted(v for v in deg if v>=c)
    ren = {v:i for i,v in enumerate(labels)}
    return sid(c,tuple(sorted((ren[i],ren[j]) for i,j in edges)))

@lru_cache(120000)
def step(D,b,ex=0):
    out = {}
    cap = min(abs(b), (3 if ex==1 else 2) if b<0 else b)
    for st,val in D:
        for c in range(cap+1):
            u = trans(st,c,b<0,ex)
            if u>=0:
                out[u] = max(out.get(u,-1000),val+c)
    hi = max(out.values())
    return tuple(sorted((u,v-hi) for u,v in out.items())),hi

@lru_cache(80000)
def dominated(X,delta,D):
    base = dict(D)
    return all(v+delta<=base.get(i,-1000) for i,v in X)

@lru_cache(80000)
def relR(D,h):
    a = max(v for i,v in D if not states[i][1])
    b = max(v for i,v in D if len(states[i][1])<=1)
    return h+max(0,a+min(h,2),b+min(h,1))

C = Counter()
bylen = Counter()
end = monotonic()+255
class Deadline(Exception): pass
class Hit(Exception): pass

def dfs(word, N,E,t,diff,used4,D,z,deletions):
    C['prefixes visited'] += 1
    if C['prefixes visited']%2048==0 and monotonic()>end:
        raise Deadline
    if 2*E + future(t,diff,abs(word[-1]) if word else 0,used4)<=0:
        C['density-pruned subtrees'] += 1
        return
    if word and (len(word)>1 or word[0]<0):
        for h in range(limit-t+1):
            r = z+relR(D,h)
            n = N+2*h
            s = r-3
            m = n-s
            if s<4 or m<5 or m%2!=1 or 2*(E+h)<=m*m-2*m-3:
                continue
            C['strict after prefix pruning'] += 1
            if h and z+2+relR(D,h-1)!=r+1:
                C['failed matching at stop'] += 1
                continue
            if any(z+d+relR(X,h)!=r+1 for X,d in deletions):
                C['failed path edge at stop'] += 1
                continue
            print("HIT: signed bags, matching, n,s,m,R,eF,eG:",
                  word,h,n,s,m,r,E+h,n*(n-1)//2-E-h,flush=True)
            raise Hit
    prev = abs(word[-1]) if word else 0
    bylen[len(word)] += 1
    for b in alphabet:
        if used4 and b==-4:
            continue
        nt,nd = extend_cover(t,diff,b)
        if nt>limit:
            continue
        ne = E+newedges(prev,b)
        u4 = used4 or b==-4
        if 2*ne+future(nt,nd,abs(b),u4)<=0:
            C['density-pruned children'] += 1
            continue
        B,dz = step(D,b)
        ds = set()
        for X,delta in deletions:
            Y,g = step(X,b)
            ds.add((Y,delta+g-dz))
        for ex in ([1] if b<0 else []) + ([2] if word else []):
            Y,g = step(D,b,ex)
            ds.add((Y,g-dz))
        # If any defect's whole boundary table is dominated by the base
        # table, no suffix or disjoint matching can make that edge critical.
        if any(dominated(X,delta,B) for X,delta in ds):
            C['dominated-defect subtrees'] += 1
            continue
        dfs(word+(b,),N+abs(b),ne,nt,nd,u4,B,z+dz,ds)

try:
    dfs((),0,0,0,0,False,start,0,set())
    status = 'complete'
except Deadline:
    status = 'partial'
except Hit:
    status = 'hit'
print("status:",status,"counts:",dict(C),"expanded prefixes by length:",sorted(bylen.items()))
print("cover-bound memo:",future.cache_info(),"transition memo:",step.cache_info())
```
