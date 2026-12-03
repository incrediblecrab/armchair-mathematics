```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import numpy as np

# Complete the rank-three address search: h<=3 implies n<=6. The only
# missing (n,h) are (7,4), (7,5), (8,5). Enumerate actual disjoint selector
# sets instead of relaxing their disjointness. Unused addresses may select
# parities in cosets that contain no singleton; ignore their support.
def spaces(n):
    gs = [[(x&4)|((x&1)<<1)|((x&2)>>1) for x in range(8)],
          [(x&1)|((x&2)<<1)|((x&4)>>1) for x in range(8)],
          [x^((x&1)<<1) for x in range(8)]]
    seen = set()
    for c in combinations_with_replacement(range(8),n):
        if c in seen: continue
        seen.add(c)
        todo = [c]
        while todo:
            u = todo.pop()
            for g in gs:
                v = tuple(sorted(g[x] for x in u))
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        W = tuple(sum(1<<j for j,t in enumerate(c) if (t&u).bit_count()%2)
                  for u in range(8))
        if len(set(W))==8: yield c,W

@lru_cache(None)
def options(X,off):
    xx = [x for x in range(8) if X>>x&1]
    d = defaultdict(set)
    for signs in product((-1,1),repeat=len(xx)-1):
        t = signs+(1,)
        S = tuple(abs(sum(v*(-1)**((u&x).bit_count()) for x,v in zip(xx,t)))
                  for u in range(8))
        a = tuple(S[u] for u in off)
        if min(a):
            d[sum(1<<u for u in range(8) if S[u])].add(a)
    return [(s,a) for s,V in d.items() for a in V if not any(
        z!=a and all(x<=y for x,y in zip(a,z)) for z in V)]

@lru_cache(None)
def selector_partitions(h):
    # Translation of all addresses multiplies each local Walsh coefficient
    # by a sign and leaves supports/magnitudes unchanged. Normalize the
    # first class to contain 0, and deduplicate by its translation orbit.
    part = set()
    def go(groups,left):
        if len(groups)==h:
            part.add(tuple(groups))
            return
        s = left
        while s:
            if (groups or s&1) and (left^s).bit_count()>=h-len(groups)-1:
                go(groups+[s],left^s)
            s = (s-1)&left
    go([],255)
    trans = [[sum(1<<(i^t) for i in range(8) if X>>i&1) for X in range(256)]
             for t in range(8)]
    return sorted(v for v in part if all(
        not T[v[0]]&1 or v<=tuple(T[x] for x in v) for T in trans))

def process(n,h,c,W,groups):
    offsets = []
    cosets = []
    for G in groups:
        C = [(1<<G[0])^w for w in W]
        offsets.append(tuple(C.index(1<<i) for i in G))
        cosets.append([sum(1<<C[j] for j in range(8) if s>>j&1) for s in range(256)])
    @lru_cache(None)
    def cases(j,X):
        G = groups[j]
        return tuple((cosets[j][s],sum(v<<(4*i) for i,v in zip(G,a)),sum(a))
                     for s,a in options(X,offsets[j]))
    profiles = set()
    full = 1<<((1<<n)-1)
    trivial = Counter()
    for part in selector_partitions(h):
        opts = [cases(j,X) for j,X in enumerate(part)]
        if not all(opts): continue
        # Every option for a selector with this address set includes these bits.
        if any(all(m&full for m,_,_ in O) for O in opts):
            trivial["full-mask partitions"]+=1
            continue
        for items in product(*opts):
            if sum(v for _,_,v in items)<=8:
                trivial["simple profiles before dedup"]+=1
                continue
            S = sum(m for m,_,_ in items)  # disjoint frequency cosets
            if S&full: continue
            profiles.add((S,sum(v for _,v,_ in items)))
    count = Counter()
    failed = []
    @lru_cache(None)
    def rows(S):
        masks = []
        while S:
            s = S.bit_length()-1
            S ^= 1<<s
            if not any(s&t==s for t in masks):
                masks.append(s)
        return np.array([[(s>>i)&1 for i in range(n)] for s in masks],dtype=int)
    for S,av in profiles:
        A = tuple((av>>(4*i))&15 for i in range(n))
        R = rows(S)
        q = R.sum(axis=0)
        N = len(R)
        for k in range(161):
            if sum(Fraction(x*x*N,64*int(y)) for x,y in zip(A,q))<=1:
                count["certified distinct nontrivial profiles"]+=1
                count["max extra masks"]=max(count["max extra masks"],k)
                break
            q += R[np.argmax(R @ ((np.asarray(A)/q)**2))]
            N += 1
        else:
            failed.append((c,A,hex(S)))
    return count,failed

for n,h in [(7,4),(7,5),(8,5)]:
    cc = Counter()
    fails = []
    for c,W in spaces(n):
        group = defaultdict(list)
        for i in range(n):
            group[min((1<<i)^w for w in W)].append(i)
        if len(group)!=h: continue
        cc["spaces"]+=1
        v,fail = process(n,h,c,W,list(group.values()))
        mx = max(cc["max extra masks"],v.pop("max extra masks",0))
        cc.update(v)
        cc["max extra masks"] = mx
        fails.extend(fail)
    print("n,h",n,h,"address partition orbits",len(selector_partitions(h)),
          dict(cc),"unresolved",len(fails),fails[:2],flush=True)
```
