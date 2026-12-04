```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

E = list(combinations(range(4), 2))
idx = {p:e for e,p in enumerate(E)}
def ei(i,j):
    return idx[tuple(sorted((i,j)))]
stars = [[ei(i,j) for i in range(4) if i!=j] for j in range(4)]
relabs = [[ei(p[i],p[j]) for i,j in E] for p in permutations(range(4))]
def canon(m):
    return min(tuple(m[e] for e in p) for p in relabs)

def survivors(d,n):
    sizes = range(1,min(d,n)+1)
    overlaps = sorted({r for a in sizes for b in sizes
                       for r in range(max(0,a+b-n),min(a,b)+1)})
    full = sum(1<<r for r in overlaps)
    ms = [m for m in range(1,full+1) if not m & ~full]
    def good(a,b,c):
        return a & ~(b|c) and b & ~(a|c) and c & ~(a|b)
    third = {(a,b):[c for c in ms if good(a,b,c)] for a in ms for b in ms}
    # A missing realizable support edge xy needs no search: two cops
    # guard the other cliques, and a third can walk from x to y while
    # the robber, if not already caught, is confined to y.
    target_values = [sum(1<<r for r in {r for b in sizes
                     for r in range(max(0,a+b-n),min(a,b)+1)}) for a in sizes]
    live = Counter()
    private = 0
    for a in ms:
        for b in ms:
            for c in third[a,b]:
                for f in ms:
                    for g in third[a,f]:
                        for h in third[b,f]:
                            if not good(c,g,h):
                                continue
                            private += 1
                            m = (a,b,c,f,g,h)
                            if any(not vals & ~(m[x]|m[y]|m[z])
                                   for x,y,z in stars for vals in target_values):
                                continue
                            live[canon(m)] += 1
    return overlaps, len(ms)**6, private, live

@lru_cache(None)
def triple_projection(n,d,a,b,r):
    # Four cells: both, only A, only B, neither. Enumerate exactly
    # the feasible pairs (|A & C|, |B & C|) for one prospective witness C.
    caps = (r,a-r,b-r,n-a-b+r)
    return {(t+x,t+y) for t,x,y,z in product(*(range(min(d,c)+1) for c in caps))
            if 1<=t+x+y+z<=d}

def inclusion(n,d,m):
    le = Counter()
    for a,b in product(range(1,min(n,d)+1),repeat=2):
        for r in range(max(0,a+b-n),min(a,b)+1):
            pairs = triple_projection(n,d,a,b,r)
            for i,j in product(range(4), repeat=2):
                if i==j and a==b==r:
                    continue
                xy = yx = True
                for k in range(4):
                    for u,v in pairs:
                        L = k==i or bool(m[ei(i,k)] & 1<<u)
                        R = k==j or bool(m[ei(j,k)] & 1<<v)
                        if L and not R: xy = False
                        if R and not L: yx = False
                        if not xy and not yx: break
                    if not xy and not yx: break
                if xy: le["equal" if yx else "strict"] += 1
    return le

def path(n,d,m):
    S = [sum(1<<j for j in C) for a in range(1,min(n,d)+1)
         for C in combinations(range(n),a)]
    V = [(i,A) for i in range(4) for A in S]
    def adj(v,w):
        i,A=v; j,B=w
        return i==j or bool(m[ei(i,j)] & 1<<(A&B).bit_count())
    N = [sum(1<<w for w,y in enumerate(V) if adj(x,y)) for x in V]
    def dfs(P,allow):
        if len(P)==6: return P
        z=P[-1]
        cand=N[z]&allow&~(1<<z)
        while cand:
            b=cand&-cand; cand^=b
            ans=dfs(P+[b.bit_length()-1],allow&~N[z])
            if ans: return ans
    for z,(i,A) in enumerate(V):
        if A != (1<<A.bit_count())-1: continue
        ans=dfs([z],(1<<len(V))-1)
        if ans:
            P=[V[w] for w in ans]
            assert len(set(P))==6 and all(adj(P[x],P[y])==(y==x+1)
                                          for x,y in combinations(range(6),2))
            return P

for d in (2,3):
    runs = {}
    for n in range(1,6*d+1):
        # The filter depends only on the feasible overlap values and the
        # possible overlap range against each size of common cop set.
        sizes=range(1,min(d,n)+1)
        sig=tuple(tuple(sorted({r for b in sizes for r in
                   range(max(0,a+b-n),min(a,b)+1)})) for a in sizes)
        runs.setdefault(sig,[]).append(n)
    classes={}
    for ns in runs.values():
        ov,total,private,live=survivors(d,ns[0])
        print("mixed d,n",d,(ns[0],ns[-1]),"overlaps",ov,
              "full-support/private/live-labeled/live-orbits",
              (total,private,sum(live.values()),len(live)),flush=True)
        for m,mult in live.items():
            classes.setdefault(m,[]).extend(ns)
    for m,ns in sorted(classes.items()):
        strict = []; equal = []
        for n in sorted(ns):
            counts=inclusion(n,d,m)
            strict.append(counts["strict"]); equal.append(counts["equal"])
        witness=None; w_n=None
        for n in sorted(ns):
            if n>6: break
            witness=path(n,d,m)
            if witness:
                w_n=n; break
        print("mask",m,"n",sorted(ns),"strict/equal inclusion orbit maxima",
              max(strict),max(equal),"first P6 ground size",w_n,"P6",witness,flush=True)
```
