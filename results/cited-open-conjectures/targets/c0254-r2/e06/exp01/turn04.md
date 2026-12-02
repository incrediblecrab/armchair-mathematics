```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import networkx as nx

# Kernel edge lists (two digits per edge) and edge-orbit representatives
# obtained in turn 1. This run does not depend on files from earlier runs.
data = """2 010101 0
4 010203121323 0
4 010102132323 0,2
6 010203121425343545 0,2
6 010203141524253435 0
6 020304121315234545 0,2,6,7
6 010204131523234545 0,1,5
6 010104132323254545 0,2
8 010203121324354647565767 0,1,5
8 010203121425343647565767 0,1,2,5,6
8 010203121425363746475657 0,2,6
8 010203141524263536475767 0
8 010203141524263537475667 0,1
8 020306121417253435456767 0,1,2,6,7,8,10
8 010206121425343537456767 0,2,3,4,10
8 020306141517242534356767 0,2,6,10
8 030406121315232745456767 0,1,3,4,5,8
8 020306121315234545476767 0,2,6,7,9
8 020304121315263745456767 0,2,8
8 020304121315234546576767 0,2,6,7,8,10
8 020406131517232345456767 0,6
8 010406131523232745456767 0,1,2,5,7,8
8 010204131523263745456767 0,1,2,8
8 010106132323254545476767 0,2
10 010405121623273438495758686979 0"""

def order(E, n):
    m = len(E)
    inc = [sum(1 << j for j,e in enumerate(E) if u in e) for u in range(n+1)]
    inf = 10**15
    cost = [inf]*(1 << m)
    cost[0] = 0
    pred = [0]*len(cost)
    for S in range(1, len(cost)):
        P = S if S.bit_count() > 1 else S & inc[n]
        best = inf
        while P:
            b = P & -P
            if cost[S^b] < best:
                best, pred[S] = cost[S^b], b
            P -= b
        if best < inf:
            k = sum(2 if u<n else 1 for u,a in enumerate(inc) if a&S and a&~S)
            cost[S] = best + (1 << k)
    seq, S = [], len(cost)-1
    while S:
        b = pred[S]
        assert b
        seq.append(E[b.bit_length()-1])
        S ^= b
    return seq[::-1]

def success(E, root, target, rootcap):
    # Frontier codes: 2*black + number of previously consumed same-color incidences.
    m = len(E)
    ends = [set(e) for e in E]
    front = [sorted(set().union(*ends[:i]) & set().union(*ends[i:]))
             for i in range(m+1)]
    @lru_cache(None)
    def transitions(i, state):
        u,v = E[i]
        known = dict(zip(front[i],state))
        free = [w for w in (u,v) if w not in known]
        out = [set(),set(),set()]
        for vals in product(*[(2,) if w==root else (0,2) for w in free]):
            at = known | dict(zip(free,vals))
            delta = sum(t-1 for t in vals)
            a,b = at[u]//2, at[v]//2
            def emit(k, lu, lv, extra):
                if ((at[u]&1)+lu > (rootcap if u==root else 1) or
                    (at[v]&1)+lv > (rootcap if v==root else 1)):
                    return
                t = tuple(at[w]+(lu if w==u else lv if w==v else 0)
                          for w in front[i+1])
                out[k].add((t,delta+extra))
            emit(0, a==b, a==b, 0)
            for x in (0,1):
                lu,lv = a==x,b==x
                if lu+lv <= 1:
                    emit(1,lu,lv,0)
                    emit(2,lu,lv,2*(2*x-1))
                    if not (lu or lv):
                        emit(2,lu,lv,0)
        return out
    @lru_cache(None)
    def visit(i, state, d):
        if i==m:
            return int(d==target)
        stride = 3**(m-1-i)
        bits = 0
        for k,ops in enumerate(transitions(i,state)):
            z = 0
            for t,dd in ops:
                z |= visit(i+1,t,d+dd)
            bits |= z << (k*stride)
        return bits
    ans = visit(0,(),0)
    visit.cache_clear()
    transitions.cache_clear()
    return ans

def group(buckets, root):
    G = nx.Graph()
    for (u,v), indices in buckets.items():
        G.add_edge(u,v,k=len(indices))
    match = nx.algorithms.isomorphism.categorical_edge_match("k",0)
    for f in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=match).isomorphisms_iter():
        assert f[root]==root
        dst = [buckets[tuple(sorted((f[u],f[v])))] for u,v in buckets]
        for images in product(*(permutations(t) for t in dst)):
            p = [None]*sum(map(len,dst))
            for src,image in zip(buckets.values(),images):
                for i,j in zip(src,image):
                    p[i]=j
            yield p

def digit_mask(strides):
    z = 1
    for s in sorted(strides):
        z |= (z<<s) | (z<<(2*s))
    return z

def fixed_mask(p, place):
    seen, strides = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        s = 0
        while i not in seen:
            s += place[i]
            seen.add(i)
            i = p[i]
        strides.append(s)
    return digit_mask(strides)

stats = defaultdict(lambda: [[0]*4 for _ in range(3)])
roots = defaultdict(int)
kernels = defaultdict(int)
for line in data.splitlines():
    sn,s,reps = line.split()
    n = int(sn)
    kernels[n] += 1
    kernel = [(int(s[i]),int(s[i+1])) for i in range(0,len(s),2)]
    for r in map(int,reps.split(',')):
        roots[n] += 1
        u,v = kernel[r]
        E = order(kernel[:r]+[(u,n)]+kernel[r+1:]+[(v,n)],n)
        place = [3**i for i in reversed(range(len(E)))]
        N = 3**len(E)
        universe = (1<<N)-1
        M,F = success(E,n,1,1),success(E,n,-1,0)
        bins = [M & ~F,F & ~M,M & F,universe ^ (M|F)]
        raw = [b.bit_count() for b in bins]
        assert sum(raw)==N
        buckets = defaultdict(list)
        for i,e in enumerate(E):
            buckets[tuple(sorted(e))].append(i)
        # A reduced block expands to a simple graph iff no parallel pair
        # of distinct segments is simultaneously bare.
        simple = universe
        for js in buckets.values():
            for a,b in combinations(js,2):
                bad = digit_mask(w for i,w in enumerate(place) if i not in (a,b))
                simple &= ~bad
        sums, simplesums, g = [0]*4,[0]*4,0
        for p in group(buckets,n):
            g += 1
            fix = universe if all(i==j for i,j in enumerate(p)) else fixed_mask(p,place)
            fs = fix & simple
            for j,b in enumerate(bins):
                sums[j] += (b&fix).bit_count()
                simplesums[j] += (b&fs).bit_count()
        assert all(x%g==0 for x in sums+simplesums)
        for t,vals in zip(stats[n], (raw,[x//g for x in sums],[x//g for x in simplesums])):
            for j,x in enumerate(vals):
                t[j] += x
        if raw[3]:
            lo = (bins[3] & -bins[3]).bit_length()-1
            print("NEITHER:",n,s,r,list(zip(E,[(lo//w)%3 for w in place])),flush=True)

expected = {2:36,4:1971,6:218241,8:35732178,10:5407965}
print("columns: M only, F only, both, neither")
for n in expected:
    raw,orb,simp = stats[n]
    assert sum(orb)==expected[n] and sum(raw)==roots[n]*3**(3*n//2+1)
    print(n,"kernels/roots",kernels[n],roots[n],"indexed",raw,
          "all orbits",orb,"simple orbits",simp)
print("totals indexed / all orbits / simple orbits",
      [[sum(stats[n][k][j] for n in expected) for j in range(4)] for k in range(3)])
```
