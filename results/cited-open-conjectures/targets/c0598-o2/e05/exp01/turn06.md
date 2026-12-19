```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A)) + (m,)

def components(A,m):
    while m:
        c = f = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & m & ~c
            c |= f
        yield c
        m ^= c

def copwin(A,m):
    while m & (m-1):
        for i in bits(m):
            if any(not ((A[i] | 1<<i) & m & ~(A[j] | 1<<j)) for j in bits(A[i]&m)):
                m ^= 1<<i
                break
        else:
            return False
    return True

def graph(A):
    g = nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return g

# Exact P6 obstruction masks, simultaneously for all possible attachments.
# For rooted attachments also forbid a P4 in H extended by x and its leaf v.
patterns = {4:defaultdict(set),5:defaultdict(set)}
for k in (4,5):
    pairs = list(combinations(range(k),2))
    for p in permutations(range(4 if k==4 else 6)):
        edges = {tuple(sorted(e)) for e in zip(p,p[1:])}
        code = sum(1<<j for j,e in enumerate(pairs) if e in edges)
        t = 1<<p[0] if k==4 else sum(1<<i for i in range(5) if (i,5) in edges)
        patterns[k][code].add(t)

@lru_cache(None)
def tables(n):
    F = (1<<(1<<n))-1
    return F, [F//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

@lru_cache(None)
def subsets(n,k):
    return [(ss,tuple((i,1<<j) for i,j in combinations(ss,2))) for ss in combinations(range(n),k)]

@lru_cache(32000)
def bad(n,ss,c):
    F,pos = tables(n)
    out = 0
    for t in patterns[len(ss)][c]:
        u = F
        for j,i in enumerate(ss):
            u &= pos[i] if t>>j & 1 else F^pos[i]
        out |= u
    return out

def masks(A,rooted):
    n = len(A)
    ok = tables(n)[0]
    for k in ((4,5) if rooted else (5,)):
        for ss,pairs in subsets(n,k):
            c = sum(1<<j for j,(i,b) in enumerate(pairs) if A[i]&b)
            if c in patterns[k]:
                ok &= ~bad(n,ss,c)
    return ok

def fp2(A,H):
    B = np.array([a | 1<<i for i,a in enumerate(A)],dtype=np.uint16)
    S = np.uint16(H) & ~(B[:,None] | B[None,:])
    if not S.all():
        return False
    N = [list(bits(int(b))) for b in B]
    ix = np.array(sum(N,[]))
    off = np.array([sum(map(len,N[:i])) for i in range(len(N))])
    def tab(B):
        a = [0]
        for b in B:
            a += [int(b)|x for x in a]
        return np.array(a,dtype=np.uint16)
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
def add_iso(A,buckets):
    g = graph(A)
    key = (tuple(sorted(dict(g.degree()).values())),tuple(sorted(nx.triangles(g).values())))
    if any(nx.is_isomorphic(g,h) for h in buckets[key]):
        return False
    buckets[key].append(g)
    return True

cores = []
basebuckets = defaultdict(list)
for G in [ext(ext(P,a),b|(q<<10)) for a,b,q in marked]+ff:
    if add_iso(G,basebuckets):
        cores.append(G)
print("Distinct order-12 bases:",len(cores),flush=True)

# When the residual H is the whole complement of N[v], every x in N(v)
# must meet H in a smallest counterexample: otherwise N(x) is a subset
# of N[v] and x folds. Each of the d masks must fit H's degree capacities.
def capacity(H,ms,d):
    caps = tuple(d-a.bit_count() for a in H)
    if min(caps)<0 or not ms:
        return False
    # Mask repetitions are allowed. This enumerates multisets, not orderings.
    ms = sorted(ms,key=lambda m:(m.bit_count(),m))
    rows = [tuple(bits(m)) for m in ms]
    @lru_cache(50000)
    def fill(t,left,c):
        if not left:
            return True
        for j in range(t,len(ms)):
            if len(rows[j])*left>sum(c):
                break
            if all(c[i] for i in rows[j]):
                a = list(c)
                for i in rows[j]:
                    a[i] -= 1
                if fill(j,left-1,tuple(a)):
                    return True
        return False
    return fill(0,d,caps)

unresolved12 = [
    (ff[2],(1984,2154,2325,2389,2410,4032)),
    (ff[3],(228,786,1352,1665,2069,2090))]
for G,ms in unresolved12:
    for d in (6,7):
        legal = [m for m in ms if 1+m.bit_count()<=d]
        cap = sum(d-a.bit_count() for a in G)
        print("order 12 residual:", "ambient order",13+d,"core degrees",
              sorted(map(int.bit_count,G)), "capacity",cap,
              "minimum required incidences",d*min(map(int.bit_count,legal)),
              "multiset feasible",capacity(G,legal,d))

# Generate all fold-reducible order-13 residuals of maximum degree <=6.
# Deleting a fold from a connected three-or-more-cop graph leaves a
# connected three-or-more-cop graph, so its order-12 base is on the list.
start = monotonic()
seen = defaultdict(list)
stats = Counter()
byd = {5:Counter(),6:Counter()}
pending = []
hard = []
for ci,H in enumerate(cores):
    if monotonic()-start>258:
        pending.append((ci,"not started"))
        continue
    h = len(H)
    g = graph(H)
    aut = []
    for pi in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        t = [0]
        for i in range(h):
            t += [a | 1<<pi[i] for a in t]
        aut.append(t)
    old = set()
    for m in bits(masks(H,False) & ~1):
        if monotonic()-start>258:
            pending.append((ci,m))
            break
        if m in old or m.bit_count()>6:
            continue
        old.update(t[m] for t in aut)
        G = ext(H,m)
        deg = [a.bit_count() for a in G]
        if max(deg)>6 or not any(not (m & ~(a | 1<<i)) for i,a in enumerate(H)):
            continue
        stats["P6-free degree-eligible extension orbits folding the new vertex"] += 1
        if not fp2(G,8191) or not add_iso(G,seen):
            continue
        stats["distinct order-13 fold-reducible two-cop-evading residuals"] += 1
        ok = masks(G,True)&~1
        dangerous = []
        for z in bits(ok):
            if z.bit_count()>5 or any(deg[i]>=6 for i in bits(z)):
                continue
            if all(copwin(G,c) for c in components(G,8191^z)):
                continue
            if fp2(ext(G,z),8191):
                dangerous.append(z)
        for d in (5,6):  # ambient order 19 or 20 respectively, full residual H
            if max(deg)>d:
                continue
            C = byd[d]
            C["eligible cores"] += 1
            ms = [z for z in dangerous if 1+z.bit_count()<=d and all(deg[i]<d for i in bits(z))]
            C["individual surviving masks"] += len(ms)
            if not ms:
                C["no individual attachment"] += 1
            elif not capacity(G,ms,d):
                C["cannot fit d attachments"] += 1
            else:
                C["survives capacity"] += 1
                hard.append((d,G,ms))
                print("ORDER-13 CAPACITY SURVIVOR",d,G,ms,flush=True)
print("Order-13 fold-reducible search:",dict(stats))
print("By maximum degree / ambient order:",{(d,14+d):dict(c) for d,c in byd.items()})
print("Unfinished bases:",pending,"capacity survivors:",len(hard),flush=True)
```
