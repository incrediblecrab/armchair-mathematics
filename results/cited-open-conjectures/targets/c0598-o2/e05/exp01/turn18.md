```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from time import monotonic
import networkx as nx
import numpy as np

# Test the next possible hard component: an order-14 H with a fold.
# Generate from ALL 84 order-13 bases. Do not bound the number or
# degrees of the vertices attached to H.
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

def fresh(A,seen):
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

@lru_cache(12000)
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

def fp2(A,F):
    B = np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint32)
    S = np.uint32(F) & ~(B[:,None]|B[None,:])
    ix = np.array([j for b in B for j in bits(int(b))])
    off = np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    def tab(bs):
        row = [0]
        for b in bs:
            row += [t|int(b) for t in row]
        return np.array(row,dtype=np.uint32)
    h = len(A)//2
    lo,hi = tab(B[:h]),tab(B[h:])
    while S.all():
        R = lo[S&((1<<h)-1)] | hi[S>>h]
        Q = np.bitwise_and.reduceat(R[ix,:],off,axis=0)
        T = S & np.bitwise_and.reduceat(Q[:,ix],off,axis=1)
        if np.array_equal(T,S):
            return True
        S = T
    return False

def easyfn(A):
    @lru_cache(None)
    def easy(m):
        edge = False
        for i in bits(m):
            nbr = A[i]&m
            if nbr:
                edge = True
                if any(not ((nbr|1<<i)&~(A[j]|1<<j)) for j in bits(nbr)):
                    return easy(m^(1<<i))
        return not edge
    return easy

L = list(combinations(range(5),2))
P = tuple(sum(1<<j for j,b in enumerate(L) if set(a).isdisjoint(b)) for a in L)
marked = [(19,19,0),(19,19,1),(19,37,0),(19,184,0),(19,524,1),
          (19,531,0),(19,531,1),(19,540,1),(184,184,0),(184,184,1),
          (184,198,0),(184,201,1)]
ff12 = [
(354,1157,778,1108,424,1553,2569,2578,2069,2276,2090,1984),
(354,1157,778,1108,424,1553,2697,2642,2069,2276,2090,1984),
(738,1413,1610,916,1256,1809,2325,2075,2154,2093,2102,1984),
(362,1221,1802,661,1256,1809,2579,2330,2213,2156,2102,1984),
(226,773,1162,340,680,1297,1545,2069,2090,2130,2148,1920)]
ff13 = [
(482,1541,2314,724,1320,2577,3081,4105,4117,4138,4178,4196,3968),
(930,1221,2314,532,1192,2385,3618,6163,5157,4169,4434,4324,3968),
(754,3333,2762,1396,2441,3593,4109,5141,4634,4389,4266,4150,4032),
(754,3333,2698,1396,2441,3593,4105,5141,4634,4389,4266,4150,4032),
(746,2437,3594,1301,2472,3601,4737,5203,4634,4453,4268,4150,4032),
(362,2757,3338,1685,2280,3857,5139,4378,4261,4138,4204,4150,4032),
(746,2437,3594,1365,2472,3601,6153,5139,4634,4389,4268,4214,4032),
(738,2309,1546,2260,808,3089,5129,4361,5266,4117,4452,4138,4032)]
start = monotonic()
seen = defaultdict(list)
base12 = [A for A in [ext(ext(P,a),b|(q<<10)) for a,b,q in marked]+ff12 if fresh(A,seen)]

def next_cores(bases):
    seen = defaultdict(list)
    result = []
    for A in bases:
        ok = masks(A,False)
        # A new vertex folds precisely when its mask is a subset of
        # some old closed neighborhood. Enumerate only those submasks.
        candidates = set()
        for i,a in enumerate(A):
            b = a | 1<<i
            m = b
            while m:
                if ok>>m&1:
                    candidates.add(m)
                m = (m-1)&b
        for m in sorted(candidates):
            G = ext(A,m)
            if fresh(G,seen) and fp2(G,(1<<len(G))-1):
                result.append(G)
    return result

base13 = next_cores(base12)+ff13
assert len(base12)==15 and len(base13)==84
cores = sorted(next_cores(base13),key=lambda A:(max(map(int.bit_count,A)),A))
print("Order-14 fold-reducible P6-free two-cop-evading cores by internal maximum degree:",
      dict(Counter(max(map(int.bit_count,A)) for A in cores)),flush=True)

F = (1<<14)-1
hist = defaultdict(Counter)
exceptions = []
finished = 0
for h,G in enumerate(cores):
    if monotonic()-start>258:
        break
    d = max(map(int.bit_count,G))
    st = hist[d]
    easy = easyfn(G)
    root = ext(G,0)
    good = []
    ok = masks(G,True)
    st["compatible attachments"] += ok.bit_count()
    for m in bits(ok):
        if not easy(F^m) and fp2(ext(root,m|(1<<14)),F):
            good.append(m)
    st["single-mask survivors"] += len(good)
    if not good:
        st["no dangerous attachment"] += 1
    else:
        for i,j in combinations(range(14),2):
            cm = (1<<i)|(1<<j)
            J = F & ~(cm|G[i]|G[j])
            if easy(J) and all(z&cm or not (z&J) for z in good):
                st["universal guard-transfer win"] += 1
                break
        else:
            exceptions.append((G,good))
            print("TRANSFER EXCEPTION: core adjacency and allowed masks:",G,good,flush=True)
    easy.cache_clear()
    finished += 1
print("Attachment results:",{d:dict(v) for d,v in hist.items()})
print("Processed",finished,"of",len(cores),"in the stated sort order; unresolved tested cores:",len(exceptions))
```
