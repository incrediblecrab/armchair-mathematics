```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from time import monotonic
import networkx as nx
import numpy as np

# Remove the ambient degree bound from the order-13 fold-reducible
# residual search. Test whether guard transfer excludes each core even
# if there are other components and arbitrarily many neighbors of v.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def graph(A):
    g = nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return g

def components(A,m):
    while m:
        c = f = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u&m&~c
            c |= f
        yield c
        m ^= c

def newtype(A,seen):
    deg = tuple(map(int.bit_count,A))
    key = tuple(sorted((deg[i],tuple(sorted(deg[j] for j in bits(a))),
                        sum((a&A[j]).bit_count() for j in bits(a))) for i,a in enumerate(A)))
    g = graph(A)
    if any(nx.is_isomorphic(g,h) for h in seen[key]):
        return False
    seen[key].append(g)
    return True

pat = {4:defaultdict(set),5:defaultdict(set)}
for k in (4,5):
    pairs = list(combinations(range(k),2))
    for p in permutations(range(4 if k==4 else 6)):
        edges = {tuple(sorted(e)) for e in zip(p,p[1:])}
        code = sum(1<<j for j,e in enumerate(pairs) if e in edges)
        t = 1<<p[0] if k==4 else sum(1<<i for i in range(5) if (i,5) in edges)
        pat[k][code].add(t)

@lru_cache(None)
def tables(n):
    F = (1<<(1<<n))-1
    return F,[F//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

@lru_cache(None)
def subsets(n,k):
    return [(ss,tuple((i,1<<j) for i,j in combinations(ss,2))) for ss in combinations(range(n),k)]

@lru_cache(35000)
def bad(n,ss,c):
    F,pos = tables(n)
    out = 0
    for t in pat[len(ss)][c]:
        u = F
        for j,i in enumerate(ss):
            u &= pos[i] if t>>j&1 else F^pos[i]
        out |= u
    return out

def masks(A,rooted):
    n = len(A)
    ok = tables(n)[0] & ~1
    for k in ((4,5) if rooted else (5,)):
        for ss,pairs in subsets(n,k):
            c = sum(1<<j for j,(i,b) in enumerate(pairs) if A[i]&b)
            if c in pat[k]:
                ok &= ~bad(n,ss,c)
    return ok

def fp2(A,H):
    B = np.array([a | 1<<i for i,a in enumerate(A)],dtype=np.uint16)
    S = np.uint16(H) & ~(B[:,None] | B[None,:])
    if not S.all():
        return False
    ix = np.array([j for b in B for j in bits(int(b))])
    off = np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    def tab(bs):
        row = [0]
        for b in bs:
            row += [t|int(b) for t in row]
        return np.array(row,dtype=np.uint16)
    lo,hi = tab(B[:7]),tab(B[7:])
    while True:
        reach = lo[S&127] | hi[S>>7]
        q = np.bitwise_and.reduceat(reach[ix,:],off,axis=0)
        T = S & np.bitwise_and.reduceat(q[:,ix],off,axis=1)
        if not T.all():
            return False
        if np.array_equal(T,S):
            return True
        S = T

def dismantler(A):
    @lru_cache(None)
    def easy(m):
        has_edge = False
        for i in bits(m):
            nbr = A[i]&m
            if nbr:
                has_edge = True
                ni = nbr | 1<<i
                if any(not (ni & ~(A[j]|1<<j)) for j in bits(nbr)):
                    return easy(m^(1<<i))
        return not has_edge
    return easy

L = list(combinations(range(5),2))
P = tuple(sum(1<<j for j,b in enumerate(L) if set(a).isdisjoint(b)) for a in L)
marked = [(19,19,0),(19,19,1),(19,37,0),(19,184,0),(19,524,1),
          (19,531,0),(19,531,1),(19,540,1),(184,184,0),(184,184,1),
          (184,198,0),(184,201,1)]
ff = [
(354,1157,778,1108,424,1553,2569,2578,2069,2276,2090,1984),
(354,1157,778,1108,424,1553,2697,2642,2069,2276,2090,1984),
(738,1413,1610,916,1256,1809,2325,2075,2154,2093,2102,1984),
(362,1221,1802,661,1256,1809,2579,2330,2213,2156,2102,1984),
(226,773,1162,340,680,1297,1545,2069,2090,2130,2148,1920)]
seen = defaultdict(list)
bases = [A for A in [ext(ext(P,a),b|(q<<10)) for a,b,q in marked]+ff if newtype(A,seen)]
assert len(bases)==15
seen = defaultdict(list)
stats = Counter()
bydeg = defaultdict(Counter)
exceptions = []
start = monotonic()
pending = []
for ci,A in enumerate(bases):
    g = graph(A)
    aut = []
    for pi in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        t = [0]
        for i in range(len(A)):
            t += [a | 1<<pi[i] for a in t]
        aut.append(t)
    old = set()
    for m in bits(masks(A,False)):
        if monotonic()-start>264:
            pending.append((ci,m))
            break
        if m in old or not any(not (m & ~(a|1<<i)) for i,a in enumerate(A)):
            continue
        old.update(t[m] for t in aut)
        G = ext(A,m)
        stats["marked fold-extension orbits"] += 1
        if not newtype(G,seen):
            continue
        stats["distinct fold-extensions"] += 1
        F = (1<<13)-1
        if not fp2(G,F):
            continue
        d = max(map(int.bit_count,G))
        C = bydeg[d]
        C["three-or-more-cop cores"] += 1
        easy = dismantler(G)
        # No degree constraints on core vertices, attachments or root.
        good = []
        root = ext(G,0)
        for z in bits(masks(G,True)):
            C["compatible single attachments"] += 1
            if easy(F^z):
                continue
            if fp2(ext(root,z|1<<13),F):
                good.append(z)
        C["surviving single masks"] += len(good)
        if not good:
            C["no dangerous attachment"] += 1
            continue
        # The two mobile cops walk to i,j with v still guarded. Once
        # there, guard v can leave if every exit from each possible
        # robber component is guarded by i or j. One cop then cleans it.
        winners = []
        for i,j in combinations(range(13),2):
            cm = (1<<i)|(1<<j)
            J = F & ~(cm|G[i]|G[j])
            if easy(J) and all(z&cm or not (z&J) for z in good):
                winners.append((i,j))
        if winners:
            C["universal guard-transfer win"] += 1
        else:
            C["requires further test"] += 1
            exceptions.append((G,good))
        easy.cache_clear()
print("Order-13 fold-reducible extensions:",dict(stats))
print("Unrestricted counts by internal maximum degree:",{k:dict(v) for k,v in sorted(bydeg.items())})
print("Unfinished bases:",pending)
print("Exceptional cores (adjacency rows, surviving masks):",exceptions,flush=True)
```
