```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

# Next parameter in the same family. Masks use actual overlap values as
# bit indices, including when some small overlaps are unrealizable.
D = 4
E = tuple(combinations(range(4), 2))
relabels = [tuple(E.index(tuple(sorted((p[i],p[j])))) for i,j in E)
            for p in permutations(range(4))]

@lru_cache(None)
def projections(n,S,a):
    # For each possible common guard label B relative to robber label A,
    # row[u] is the bitset of guard overlaps with exits X having |A&X|=u.
    out = set()
    for b in S:
        for r in range(max(0,a+b-n),min(a,b)+1):
            row = [0]*(D+1)
            caps = (r,a-r,b-r,n-a-b+r)
            for t,x,y,z in product(*(range(1+min(D,c)) for c in caps)):
                if t+x+y+z in S:
                    row[t+x] |= 1<<(t+y)
            out.add(tuple(row))
    return out

@lru_cache(None)
def private_stars(full):
    ms = [m for m in range(1,full+1) if not m & ~full]
    return [s for s in combinations(ms,3)
            if all(x & ~(y|z) for x,y,z in ((s[0],s[1],s[2]),
                                             (s[1],s[0],s[2]),
                                             (s[2],s[0],s[1])))]

def search(n,S):
    feasible = {a:sum(1<<u for u in {u for b in S for u in
                         range(max(0,a+b-n),min(a,b)+1)}) for a in S}
    full = 0
    for v in feasible.values(): full |= v
    @lru_cache(None)
    def cover(a,m,g):
        if not m: return True
        for row in projections(n,S,a):
            if all(not (m>>u)&1 or not v & ~g for u,v in enumerate(row)):
                return True
        return False

    thirds = {}
    stars = []
    for s in private_stars(full):
        if any(not v & ~(s[0]|s[1]|s[2]) for v in feasible.values()):
            continue
        # The two guards may both take B, or one may take A and the other
        # B. Their choice may depend on the robber's observed label size.
        for j in range(3):
            m,g,h = s[j],s[(j+1)%3],s[(j+2)%3]
            if all(cover(a,m,g|h) or cover(a,m&~g,h) or cover(a,m&~h,g)
                   for a in S):
                break
        else:
            stars.append(s)
            for x,y,z in permutations(s):
                thirds.setdefault((x,y),set()).add(z)

    reps = Counter()
    for a,b,c in stars:  # sort the three edges at the root, factor 3!
        for f in range(1,full+1):
            gs = thirds.get((a,f),())
            hs = thirds.get((b,f),())
            for g in gs:
                for h in hs:
                    if h in thirds.get((c,g),()):
                        m = (a,b,c,f,g,h)
                        key = min(tuple(m[e] for e in p) for p in relabels)
                        reps[key] += 6
    return len(stars),reps

@lru_cache(None)
def labels(n,S):
    L = tuple(sum(1<<x for x in t) for a in S for t in combinations(range(n),a))
    return L,{x:j for j,x in enumerate(L)}

@lru_cache(None)
def rows(n,S,m):
    L,_ = labels(n,S)
    return tuple(sum(1<<j for j,y in enumerate(L) if m>>((x&y).bit_count())&1)
                 for x in L)

def bits(v):
    while v:
        t = v&-v
        yield t.bit_length()-1
        v ^= t

@lru_cache(None)
def triangle(n,S,ab,ac,bc):
    # Search for a path with clique sequence A,A,B,B,C,C. Enumerate the
    # first two labels up to ground-set permutation (sizes and overlap).
    L,idx = labels(n,S)
    U = (1<<len(L))-1
    AB,AC,BC = (rows(n,S,m) for m in (ab,ac,bc))
    for a,b in product(S,repeat=2):
        p = idx[(1<<a)-1]
        for k in range(max(0,a+b-n),min(a,b)+1):
            q = idx[((1<<k)-1) | (((1<<(b-k))-1)<<a)]
            if p==q: continue
            W = U & ~(AC[p]|AC[q])
            if W.bit_count()<2: continue
            B4 = U & ~(AB[p]|AB[q])
            for r in bits(AB[q]&~AB[p]):
                clean = W & ~BC[r]
                if clean.bit_count()<2: continue
                for s in bits(B4):
                    T = clean & BC[s]
                    V = clean & ~BC[s]
                    if T and V:
                        t,v = next(bits(T)),next(bits(V))
                        P = ((0,L[p]),(0,L[q]),(1,L[r]),(1,L[s]),(2,L[t]),(2,L[v]))
                        masks = {(0,1):ab,(0,2):ac,(1,2):bc}
                        for i,j in combinations(range(6),2):
                            u,x=P[i]; w,y=P[j]
                            assert (u==w or bool(masks[u,w]>>((x&y).bit_count())&1))==(j==i+1)
                        return P

def path_cert(n,S,m):
    for i,j,k in permutations(range(4),3):
        get = lambda a,b: m[E.index(tuple(sorted((a,b))))]
        P = triangle(n,S,get(i,j),get(i,k),get(j,k))
        if P:
            return tuple(((i,j,k)[v],x) for v,x in P)

for mode in ("uniform","mixed"):
    states = {}
    misses = {}
    samples = {}
    allreps = set()
    for n in range(4,6*D+1):
        S = (D,) if mode=="uniform" else tuple(range(1,D+1))
        count,reps = search(n,S)
        allreps.update(reps)
        bad = []
        for m in reps:
            P = path_cert(min(n,8),S,m)
            if P is None: bad.append(m)
            elif not samples: samples[m] = P
        key = count,sum(reps.values()),len(reps),len(bad)
        states.setdefault(key,[]).append(n)
        if bad:
            misses[n] = bad
    print(mode,"d=4: n -> (surviving unordered stars, labeled K4 masks, clique-orbits, no certified triangle P6)",flush=True)
    for k,ns in states.items(): print(ns,k)
    print("distinct surviving orbits over all n:",len(allreps),
          "sample mask/path:",samples,flush=True)
    if len(allreps)<=20: print("all surviving masks:",sorted(allreps))
    for n,ms in misses.items(): print("needs further path search",n,len(ms),ms[:10])
```
