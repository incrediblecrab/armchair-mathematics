```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def union(it):
    return reduce(or_, it, 0)
def mask(it):
    return sum(1<<j for j in it)

# Keep the marked square 0,1,3,2 in the folded cube. Choose ANY subset
# of the other 12 vertices; allow one extra vertex with ANY P6-free,
# square-dominated attachment, including attachments that create triangles.
# The final lift substitutes an induced C4 at every base vertex.
D0 = (0,1,3,2)
gen = (1,2,4,8,15)
A0 = [mask(i^d for d in gen) for i in range(16)]
rest = sorted(set(range(16))-set(D0))
acts = []
for a in permutations(gen[:2]):
    for b in permutations(gen[2:]):
        p = a+b
        acts.append([reduce(int.__xor__,(p[j] for j in bits(i)),0) for i in range(16)])
subs = []
for k in range(12,-1,-1):
    for X in combinations(rest,k):
        v = mask(X)
        if all(v<=mask(p[i] for i in X) for p in acts):
            subs.append(D0+X)

E5 = list(combinations(range(5),2))
bad = defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    e = {tuple(sorted(t)) for t in zip(p,p[1:])}
    bad[mask(j for j,t in enumerate(E5) if t in e)].add(mask(i for i in range(5) if (i,5) in e))
def attachments(A):
    n = len(A)
    arr = np.arange(1<<n,dtype=np.int32)
    arr = arr[(arr&15)!=0]
    for T in combinations(range(n),5):
        h = mask(k for k,(i,j) in enumerate(E5) if A[T[i]]>>T[j]&1)
        if h in bad:
            v = mask(T)
            for s in bad[h]:
                arr = arr[(arr&v)!=mask(T[i] for i in bits(s))]
    return arr

def frozen(A,C,r,move):
    # Exact quotient on the C4 lift. A winning robber never shares a
    # frozen guard's bag: it has no safe exit and an external neighbor
    # dominates the bag. For the mobile cop alone, sharing its bag is
    # allowed: choose the antipode. An in-bag mobile move can be matched
    # by the antipode's corresponding move; all cross-bag joins are complete.
    n = len(A)
    V = (1<<n)-1
    N = [s|1<<j for j,s in enumerate(A)]
    @lru_cache(None)
    def spread(s):
        return union(N[i] for i in bits(s))
    @lru_cache(None)
    def table(a,b):
        rem = V & ~(N[a]|N[b])
        safe = [rem & ~t for t in A]
        x = safe
        while True:
            w = [spread(s) for s in x]
            y = [reduce(and_,(w[j] for j in bits(N[i])),s) for i,s in enumerate(safe)]
            if y==x:
                return x
            x = y
    least = n
    for a,b,c in move:
        s = N[r] & table(a,b)[c] & table(a,c)[b] & table(b,c)[a]
        least = min(least,s.bit_count())
        if not s:
            break
    return least

def direct(A):
    n = len(A)
    V = (1<<n)-1
    N = [s|1<<i for i,s in enumerate(A)]
    counts = [0]*6
    def path(v,d,av):
        counts[d-1] += 1
        t = av&A[v]
        if d==5:
            counts[5] += t.bit_count()
        else:
            for j in bits(t):
                path(j,d+1,av&~N[v])
    for i in range(n):
        path(i,1,V^(1<<i))
    assert counts[-1]==0
    # Up to 68 vertices: never truncate the second word.
    U = np.uint64
    W = (n+63)//64
    word = lambda s,k: U((s>>(64*k))&((1<<64)-1))
    nb = [np.array([word(s,k) for s in N]) for k in range(W)]
    safe = [word(V,k)^(z[:,None,None]|z[None,:,None]|z[None,None,:])
            for k,z in enumerate(nb)]
    tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    adj = [list(bits(s)) for s in N]
    x = safe
    hist = []
    while True:
        t = [v[tri] for v in x]
        hist.append((sum(int(s).bit_count() for a in t for s in a),
                     int(np.count_nonzero(reduce(np.bitwise_or,t)))))
        ys = []
        for k in range(W):
            w = np.zeros_like(safe[0])
            for i in range(n):
                np.bitwise_or(w,nb[k][i],out=w,where=(x[i//64]&U(1<<(i%64)))!=0)
            for ax in range(3):
                y = np.moveaxis(w,ax,0)
                w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[t],axis=0)
                                          for t in adj]),0,ax)
            ys.append(w&safe[k])
        if all(np.array_equal(a,b) for a,b in zip(x,ys)):
            return counts,hist
        x = ys

def search():
    end = monotonic()+228
    tally = Counter()
    C = (1,2,3)  # omission of vertex 0; symmetries used above fix that vertex
    print("square-preserving subset orbits with the omission marked:",len(subs),flush=True)
    for K in subs:
        if monotonic()>end:
            print("time limit; last completed outer orbits",tally['finished subsets'],flush=True)
            break
        n = len(K)
        V = (1<<n)-1
        A = [mask(j for j,v in enumerate(K) if A0[u]>>v&1) for u in K]
        N = [s|1<<i for i,s in enumerate(A)]
        P = attachments(A)
        # Precompute cop moves using only old vertices. If an old private
        # root lacks a reply to some such move, the new vertex itself must
        # be adjacent to that root and avoid the union of ALL killing triples.
        moves = sorted({tuple(sorted(t)) for t in product(*(bits(N[c]) for c in C))})
        data = [(T,mask(set(T)),V & ~union(N[t] for t in T)) for T in moves]
        roots = list(bits(V & ~union(N[c] for c in C)))
        filters = {}
        for r in roots:
            missing = [s for T,s,free in data if not free&N[r]]
            filters[r] = (1<<r,union(missing)) if missing else (0,0)
        # If a cop triple already dominates the base, the new vertex MUST
        # avoid all three. This prefilter never rejects smaller-order survivors:
        # they are tested separately below when no old dominating triple exists.
        dom = [t for t in combinations(range(n),3) if union(N[i] for i in t)==V]
        forbidden = union(mask(t) for t in dom)
        tally['P6-free one-vertex attachments'] += len(P)
        P = P[(P&forbidden)==0]
        if not dom:
            P = [-1]+list(map(int,P))
        else:
            P = list(map(int,P))
        for t in P:
            if t==-1:
                possible = [r for r,(need,ban) in filters.items() if not need]
                G = A
            else:
                possible = [r for r,(need,ban) in filters.items() if t&need==need and not t&ban]
                if t&15==1 and all((free&t) or not tm&t for _,tm,free in data):
                    possible.append(n)
                if not possible:
                    continue
                G = [s|(((t>>i)&1)<<n) for i,s in enumerate(A)]+[t]
            if not possible:
                continue
            nn = len(G)
            VV = (1<<nn)-1
            NG = [s|1<<i for i,s in enumerate(G)]
            if t!=-1 and any((NG[i]|NG[j]|NG[n])==VV for i,j in combinations(range(n),2)):
                continue
            dests = sorted({tuple(sorted(u)) for u in product(*(bits(NG[c]) for c in C))})
            safe = [VV & ~union(NG[i] for i in T) for T in dests]
            for r in possible:
                if not all(NG[r]&s for s in safe):
                    continue
                tally['private roots surviving strict one-move safety'] += 1
                least = frozen(G,C,r,dests)
                if not least:
                    continue
                # Check that we are actually in the remaining biclique case.
                excluded = False
                for k,deg in ((4,[1,2,2,3]),(6,[2]*6)):
                    for T in combinations(range(nn),k):
                        v = mask(T)
                        if (union(NG[i] for i in T)!=VV or
                            sorted((G[i]&v).bit_count() for i in T)!=deg):
                            continue
                        w = 1<<T[0]
                        for _ in range(k):
                            w |= union(G[i] for i in bits(w))&v
                        if w==v:
                            excluded = True
                            break
                    if excluded:
                        break
                if excluded:
                    tally['exact roots but dominating paw or C6'] += 1
                    continue
                L = [union(15<<(4*j) for j in bits(G[i//4])) |
                     (1<<(4*(i//4)+(i+1)%4)) | (1<<(4*(i//4)+(i-1)%4))
                     for i in range(4*nn)]
                print("EXACT one-move survivor: outer subset, extra mask, base cops/root,",
                      "distinct projected moves, minimum jointly evasive reply bags:",
                      K,t,C,r,len(dests),least,flush=True)
                print("base earlier-neighbor masks",[s&((1<<i)-1) for i,s in enumerate(G)],
                      "lift oriented P1..P6 and unrestricted three-cop fixed point",direct(L),flush=True)
                print("search counts",dict(tally),flush=True)
                return
        tally['finished subsets'] += 1
    print("search counts",dict(tally),flush=True)

search()
```
