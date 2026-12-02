```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="rooted-kernel-", dir="."))
src = r'''
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from time import monotonic
import networkx as nx

# Strings and edge-orbit representatives from the kernel enumeration.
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

def cases():
    for line in data.splitlines():
        n, s, rr = line.split()
        E = [(int(s[i]), int(s[i+1])) for i in range(0,len(s),2)]
        for r in map(int,rr.split(',')):
            u,v = E[r]
            yield int(n),s,r,E[:r]+[(u,int(n))]+E[r+1:]+[(v,int(n))]

def order(E, n):
    # Minimize sum of frontier-state bounds. Start at an edge of the fixed root.
    m = len(E)
    inc = [sum(1<<j for j,e in enumerate(E) if u in e) for u in range(n+1)]
    cost, pred = [0]*(1<<m), [0]*(1<<m)
    for S in range(1,1<<m):
        P = S if S.bit_count()>1 else S & inc[n]
        best, choice = 10**12, 0
        while P:
            b = P & -P
            c = cost[S^b]
            if c < best:
                best, choice = c, b
            P -= b
        k = sum(2 if u<n else 1 for u,a in enumerate(inc) if a&S and a&~S)
        cost[S],pred[S] = best+(1<<k),choice
    S = (1<<m)-1
    seq = []
    while S:
        b = pred[S]
        assert b
        seq.append(E[b.bit_length()-1])
        S ^= b
    return seq[::-1]

def masks(E, root, target, rootcap):
    # Bit j = success for base-3 word j, first segment most significant.
    m = len(E)
    verts = [set(e) for e in E]
    front = [tuple(sorted(set.union(set(),*verts[:i]) & set.union(set(),*verts[i:])))
             for i in range(m+1)]
    powers = [3**(m-i-1) for i in range(m)]
    @lru_cache(None)
    def trans(i, st):
        u,v = E[i]
        known = dict(zip(front[i],st))
        free = [w for w in (u,v) if w not in known]
        out = [set(),set(),set()]
        # Vertex codes 0,1 = white with load 0,1; 2,3 = black with load 0,1.
        for vals in product(*[(2,) if w==root else (0,2) for w in free]):
            at = known.copy()
            at.update(zip(free,vals))
            delta = sum(t-1 for t in vals)
            a,b = at[u]//2, at[v]//2
            def emit(k,lu,lv,extra):
                if ((at[u]&1)+lu > (rootcap if u==root else 1) or
                    (at[v]&1)+lv > (rootcap if v==root else 1)):
                    return
                t = tuple(at[w]+(lu if w==u else lv if w==v else 0) for w in front[i+1])
                out[k].add((t,delta+extra))
            emit(0,a==b,a==b,0)
            for x in (0,1):
                lu,lv = (a==x),(b==x)
                if lu+lv>1:
                    continue
                emit(1,lu,lv,0)
                emit(2,lu,lv,2*(2*x-1))
                if not (lu or lv):
                    emit(2,lu,lv,0)
        return out
    @lru_cache(None)
    def solve(i,st,d):
        if i==m:
            return int(d==target)
        w = powers[i]
        ans = 0
        for k,ops in enumerate(trans(i,st)):
            val = 0
            for t,dd in ops:
                val |= solve(i+1,t,d+dd)
            ans |= val << (k*w)
        return ans
    res = solve(0,(),0)
    solve.cache_clear()
    trans.cache_clear()
    return res

def group(E,root):
    buckets = defaultdict(list)
    for j,e in enumerate(E):
        buckets[tuple(sorted(e))].append(j)
    G = nx.Graph()
    for (u,v),js in buckets.items():
        G.add_edge(u,v,k=len(js))
    match = nx.algorithms.isomorphism.categorical_edge_match("k",0)
    for f in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=match).isomorphisms_iter():
        assert f[root]==root
        dst = [buckets[tuple(sorted((f[u],f[v])))] for u,v in buckets]
        for pp in product(*(permutations(t) for t in dst)):
            p = list(range(len(E)))
            for src,d in zip(buckets.values(),pp):
                for i,j in zip(src,d):
                    p[i]=j
            yield p

def fixed_mask(p):
    m = len(p)
    # A cycle has a single ternary digit; summing its place values gives its stride.
    seen, strides = set(), []
    for i in range(m):
        if i in seen:
            continue
        s = 0
        while i not in seen:
            s += 3**(m-1-i)
            seen.add(i)
            i = p[i]
        strides.append(s)
    bits = 1
    for s in sorted(strides):
        bits |= (bits << s) | (bits << (2*s))
    return bits

def compute(case):
    n,s,r,E0 = case
    E = order(E0,n)
    M = masks(E,n,1,1)
    F = masks(E,n,-1,0)
    N = 3**len(E)
    both = M & F
    good = M | F
    # Bin order: M only, F only, both, neither.
    A = [M ^ both,F ^ both,both,((1<<N)-1)^good]
    raw = [z.bit_count() for z in A]
    tot = [0]*4
    size = 0
    for p in group(E,n):
        size+=1
        if all(j==k for j,k in enumerate(p)):
            counts = raw
        else:
            fix = fixed_mask(p)
            counts = [(z&fix).bit_count() for z in A]
        tot = [u+v for u,v in zip(tot,counts)]
    assert all(t%size==0 for t in tot) and sum(raw)==N
    orbit = [t//size for t in tot]
    if raw[-1]:
        low = (A[-1]&-A[-1]).bit_length()-1
        digs = [(low//3**i)%3 for i in reversed(range(len(E)))]
        print("NEITHER witness",n,s,r,list(zip(E,digs)),flush=True)
    return raw,orbit
'''
(work/'engine.py').write_text(src)
print("saved",work,flush=True)
exec(compile(src,"engine.py","exec"))
cc=list(cases())
for c in (cc[0],cc[1],cc[2],cc[3],cc[-1]):
    t=monotonic()
    print(c[:3],compute(c),"seconds",round(monotonic()-t,2),flush=True)
```
