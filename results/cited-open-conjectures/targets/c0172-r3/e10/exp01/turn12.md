```python
from functools import lru_cache
from itertools import product
from collections import Counter
from math import perm

# Independently count disk colorings over the integers, without SAT,
# the step-two shortcut, or any core-validity requirement.
def disk(k, edges, rim_hubs):
    r = len(rim_hubs)
    N = [set() for _ in range(k+r)]
    def edge(a,b):
        assert a != b
        N[a].add(b)
        N[b].add(a)
    for a,b in edges:
        edge(a,b)
    for j,hs in enumerate(rim_hubs):
        edge(k+j,k+(j+1)%r)
        for h in hs:
            edge(h,k+j)
    return N

def runs(r, hubs, lengths):
    R = [set() for _ in range(r)]
    p = 0
    for h,L in zip(hubs,lengths,strict=True):
        for d in range(L+1):
            R[(p+d)%r].add(h)
        p += L
    assert p == r
    return R

def regression():
    walk = (0,1,2,0,3,4)
    E = list(zip(walk,walk[1:]+walk[:1]))
    return disk(5,E,runs(22,walk,(4,3,4,4,4,3))),5

def octagon(lengths):
    E = [(i,(i+1)%8) for i in range(8)]
    E += [(i,(i+2)%8) for i in (0,2,4,6)]+[(0,4)]
    R = runs(sum(lengths),(6,7,0),lengths)
    R[0].update(range(6))
    return disk(8,E,R),8

def orbits(k,t=()):
    if len(t)==k:
        yield t
    else:
        for x in range(min(4,2+max(t,default=-1))):
            yield from orbits(k,t+(x,))

bit = (1,2,4,8)
pop = [m.bit_count() for m in range(16)]
cap = [15 if v>=3 else m for m,v in enumerate(pop)]
def census(N,k):
    r = len(N)-k
    core = [sorted(i for i in s if i<k) for s in N[:k]]
    hs = [sorted(i for i in s if i<k) for s in N[k:]]
    last = [max(j for j in range(r) if h in hs[j]) for h in range(k)]
    assert all(len(s)>=3 for s in N)
    assert all(s-{i for i in s if i<k}=={k+(j-1)%r,k+(j+1)%r}
               for j,s in enumerate(N[k:]))
    def counts(t):
        M = [sum(bit[c] for c in {t[w] for w in s}) for s in core]
        valid = all(pop[m]>=min(3,len(s)) for m,s in zip(M,core))
        S = [sum(bit[c] for c in {t[w] for w in s}) for s in hs]
        # At rim i, these are all possible colors of its next neighbor
        # conditional on the previous neighbor's color a.
        ok = [[tuple(b for b in range(4) if pop[s|bit[a]|bit[b]]>=3)
               for a in range(4)] for s in S]
        needs = [[h for h in g if pop[M[h]]<3] for g in hs]
        init = sum(m<<(4*h) for h,m in enumerate(M) if pop[m]<3)
        @lru_cache(None)
        def supply(j,packed,c):
            for h in needs[j]:
                sh=4*h
                val=cap[((packed>>sh)&15)|bit[c]]
                if j==last[h] and val!=15:
                    return -1
                packed=(packed&~(15<<sh))|((val if j<last[h] else 0)<<sh)
            return packed
        @lru_cache(None)
        def suffix(j,a,b,packed,x,y):
            if j==r:
                assert packed==0
                return int(x in ok[-1][a] and y in ok[0][b])
            total=0
            for c in ok[j-1][a]:
                m=supply(j,packed,c)
                if m>=0:
                    total+=suffix(j+1,b,c,m,x,y)
            return total
        ways=0
        for x in range(4):
            m=supply(0,init,x)
            if m<0: continue
            for y in range(4):
                f=supply(1,m,y)
                if f>=0:
                    ways+=suffix(2,x,y,f,x,y)
        supply.cache_clear()
        suffix.cache_clear()
        return valid,ways
    maps,solutions=Counter(),Counter()
    extremes={}
    for t in orbits(k):
        valid,z=counts(t)
        w=perm(4,len(set(t)))
        maps[valid,bool(z)]+=w
        solutions[valid]+=w*z
        if z:
            e=extremes.setdefault(valid,[(z,t),(z,t)])
            if z<e[0][0]: e[0]=(z,t)
            if z>e[1][0]: e[1]=(z,t)
    assert sum(maps.values())==4**k
    return dict(sorted(maps.items())),dict(sorted(solutions.items())),extremes

for name,(N,k) in [("27-vertex regression",regression()),
                    ("19-vertex shared supplier",octagon((4,3,4))),
                    ("exceptional short collar",octagon((2,2,2)))]:
    maps,sol,ext=census(N,k)
    print(name,"core maps (core-valid, extends):",maps,flush=True)
    print("full labeled colorings by core validity:",sol,"total",sum(sol.values()),
          "min/max positive extensions per fixed core, with examples:",ext,flush=True)
    if k==5:
        assert sum(sol.values())==2209961304
```
