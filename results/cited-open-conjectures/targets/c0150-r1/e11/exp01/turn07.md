```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations
from math import comb
import sympy as sp

# Complete the same-free-piece test at orders 20--23. Only enumerate
# full trees for pairs that tie in a centroid-based high-pole test.
x, K = 16, 11
D = [1]
for n in range(1, 116):
    D.append(D[-1]*(1-x**n))

@cache
def gaussian(n,j):
    q,r = divmod(D[n],D[j]*D[n-j])
    assert not r
    return q

@cache
def scale(n,j):
    q,r = divmod(D[n],D[j]*(1-x**(n-j)))
    assert not r
    return q

def mul(f,g,cap=115):
    n = min(len(f)+len(g)-1,cap+1)
    if f==(1,):
        return g[:n]
    if g==(1,):
        return f[:n]
    out = [0]*n
    for i,c in enumerate(f[:n]):
        if c:
            for j,b in enumerate(g[:n-i]):
                if b:
                    out[i+j] += c*b*gaussian(i+j,j)
    return tuple(out)

@lru_cache(maxsize=8192)
def tail(R):
    n = len(R)
    return R + (-sum(c*scale(n,j) for j,c in enumerate(R)),)

size,kids,G,paths,by = [],[],[],[],{}
unit = (1,)+(0,)*K

def forests(rem,cap,first=0):
    if rem==0:
        yield ()
    elif rem>0:
        for i in range(first,bisect_right(size,min(rem,cap))):
            for rest in forests(rem-size[i],cap,i):
                yield (i,)+rest

@lru_cache(maxsize=16384)
def forest(ids):
    if not ids:
        return (1,)
    return mul(forest(ids[:-1]),G[ids[-1]])

for s in range(1,K+1):
    start = len(size)
    for ids in list(forests(s-1,s-1)):
        i = len(size)
        R = forest(ids)
        g = tail(R)
        F = list(unit)
        F[s] = g[s]
        for k in range(s+1,K+1):
            F[k] = -sum(gaussian(k,j)*R[j]*F[k-j]
                        for j in range(1,min(s-1,k-s)+1))
        F = tuple(F)
        assert mul(R,F,K)==g+(0,)*(K-s)
        spots = [(F,(i,))]
        for j in sorted(set(ids)):
            spots.extend((mul(F,h,K),(i,)+p) for h,p in paths[j])
        size.append(s)
        kids.append(ids)
        G.append(g)
        paths.append(spots)
    by[s] = range(start,len(size))
assert [len(v) for v in by.values()]==[1,1,2,4,9,20,48,115,286,719,1842]

@lru_cache(maxsize=8192)
def reroot(ids,path):
    parent = None
    for j in path:
        pos = ids.index(j)
        R = forest(ids[:pos]+ids[pos+1:])
        parent = tail(R if parent is None else mul(R,parent))
        ids = kids[j]
    R = forest(ids)
    return R if parent is None else mul(R,parent)

def chainN(A,B):
    R = A
    for V in (B,A,A,B):
        R = mul(V,tail(R))
    return (-1)**len(R)*tail(R)[-1]

z = sp.symbols("z")
@cache
def cyclo(r):
    return int(sp.Poly(sp.cyclotomic_poly(r,z),z).eval(x))

def unique_counts(a,cap):
    # DP for number of free trees and sum of binomial(root orbits,2).
    # A branch type contributes its vertex orbits once, not once per copy.
    tab = [[0,0,0] for _ in range(a)]
    tab[0] = [1,1,0]  # centroid
    for i in range(bisect_right(size,cap)):
        s,v = size[i],len(paths[i])
        for w in range(a-1,s-1,-1):
            for j in range(w-s,-1,-s):
                n,b,c = tab[j]
                tab[w][0] += n
                tab[w][1] += b+v*n
                tab[w][2] += c+v*b+comb(v,2)*n
    return tab[-1][0],tab[-1][2]

def run(a,bi):
    h = a//2 if bi else (a-1)//2
    if bi:
        types = by[h]
        n = len(types)
        v = [len(paths[i]) for i in types]
        count = n*(n+1)//2
        pairs = n*sum(comb(t,2) for t in v)+(sum(v)**2-sum(t*t for t in v))//2
    else:
        types = range(bisect_right(size,h))
        count,pairs = unique_counts(a,h)

    # In a bicentroid tree with halves I,J, take the common reference
    # R_I R_J F_I F_J. Reaching a root in I divides it by F_I and
    # the F's on its descent path, up to factors 1+O(u^(h+1)).
    # Thus paths[I] already contains exactly the required extra factor.
    marks = [(hp[:h+1],i,p) for i in types for hp,p in paths[i]]
    if not bi:
        marks.append((unit[:h+1],-1,()))
    profiles = set(hp for hp,i,p in marks)
    ambiguous = set()
    for k in range(1,h+1):
        m,seen = cyclo(5*a-k),{}
        for hp in profiles:
            key = hp[:k],hp[k]%m
            if key in seen and seen[key]!=hp[k]:
                ambiguous.add(key)
            seen[key] = hp[k]

    groups = defaultdict(list)
    for hp,i,p in marks:
        key = (0,hp)
        if ambiguous:
            for k in range(1,h+1):
                prefix = hp[:k],hp[k]%cyclo(5*a-k)
                if prefix in ambiguous:
                    key = (k,prefix)
                    break
        groups[key].append((i,p))

    hist = Counter()
    unresolved = []
    checksum = 1
    def check(ids,p,jds,t):
        nonlocal checksum
        A,B = reroot(ids,p),reroot(jds,t)
        assert len(A)==len(B)==a
        k = next((k for k in range(1,a) if A[k]!=B[k]),None)
        if k is not None:
            v = (A[k]-B[k]) % cyclo(5*a-k)
            if v:
                hist[k] += 1
                checksum = checksum*(v*v % 167772161) % 167772161
                return
        if chainN(A,B)!=chainN(B,A):
            hist["full"] += 1
        else:
            hist["unresolved"] += 1
            if len(unresolved)<5:
                def rooted(ids,path):
                    def enc(ids):
                        return tuple(sorted(enc(kids[i]) for i in ids))
                    parent = None
                    for i in path:
                        j = ids.index(i)
                        sub = enc(ids[:j]+ids[j+1:])
                        parent = sub if parent is None else tuple(sorted(sub+(parent,)))
                        ids = kids[i]
                    return enc(ids) if parent is None else tuple(sorted(enc(ids)+(parent,)))
                unresolved.append((rooted(ids,p),rooted(jds,t)))

    for group in groups.values():
        for (i,p),(j,t) in combinations(group,2):
            if bi:
                if i!=j:
                    check(kids[i]+(j,),p[1:],kids[j]+(i,),t[1:])
                else:
                    for other in types:
                        ids = kids[i]+(other,)
                        check(ids,p[1:],ids,t[1:])
            else:
                used = tuple(sorted({b for b in (i,j) if b>=0}))
                rem = a-1-sum(size[b] for b in used)
                for rest in forests(rem,h):
                    ids = rest+used
                    check(ids,p,ids,t)

    print("order, centroid kind, free pieces, inequivalent-root pairs, prefix separated,",
          "remaining by separating k, ambiguous prefix classes, remaining residue checksum:",
          a,"edge" if bi else "vertex",count,pairs,pairs-hist.total(),
          sorted(hist.items(),key=lambda kv:str(kv[0])),len(ambiguous),checksum,flush=True)
    if unresolved:
        print("unresolved rooted child-tuple pairs:",unresolved,flush=True)
    return count,pairs,hist["unresolved"]

expected = {19:317955,20:823065,21:2144505,22:5623756,23:14828074}
for a in expected:
    out = [run(a,False)]
    if not a%2:
        out.append(run(a,True))
    free,pairs,left = map(sum,zip(*out))
    assert free==expected[a]
    if a==19:
        assert pairs==33023322
    print("combined:",a,free,pairs,left,flush=True)
```
