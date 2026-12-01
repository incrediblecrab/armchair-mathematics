```python
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def incidence(m, lines, weights):
    g = nx.Graph()
    colors = list(weights) + [-L.bit_count() for L in lines]
    for i, c in enumerate(colors):
        g.add_node(i, c=c)
    for j, L in enumerate(lines, m):
        g.add_edges_from((j, b.bit_length()-1) for b in bits(L))
    invariant = tuple(sorted((c, tuple(sorted(colors[j] for j in g[i])))
                             for i, c in enumerate(colors)))
    return invariant, g

def isnew(buckets, m, lines, w):
    key, g = incidence(m, lines, w)
    bucket = buckets[key]
    if any(nx.is_isomorphic(g, h, node_match=lambda x,y: x['c']==y['c'])
           for h in bucket):
        return False
    bucket.append(g)
    return True

# A simple rank-three geometry is determined by its lines of size >=3.
# Adding a point enlarges a disjoint collection of old lines (including pairs).
cores = {2: [()]}
for m in range(2, 8):
    nxt, buckets = [], defaultdict(list)
    for old in cores[m]:
        lines = list(old)
        for i,j in combinations(range(m), 2):
            pair = (1<<i)|(1<<j)
            if not any(pair & L == pair for L in old):
                lines.append(pair)
        def extend(start, used, chosen):
            new = tuple(sorted([L for L in old if L not in chosen] +
                               [L|(1<<m) for L in chosen]))
            if isnew(buckets, m+1, new, (1,)*(m+1)):
                nxt.append(new)
            for k in range(start,len(lines)):
                L = lines[k]
                if not L & used:
                    extend(k+1, used|L, chosen+(L,))
        extend(0,0,())
    cores[m+1] = nxt
print("unweighted line systems incl. all-collinear:",
      {m:len(v) for m,v in cores.items()}, flush=True)

def compositions(total, k):
    if k == 0:
        if total == 0:
            yield ()
    elif k == 1:
        if total >= 1:
            yield (total,)
    else:
        for i in range(1,total-k+2):
            for tail in compositions(total-i,k-1):
                yield (i,)+tail

def make_rank(n,d,lines,w):
    classes = [1<<i for i,v in enumerate(w) for _ in range(v)]
    classes += [0]*(n-len(classes))
    proj = [0]*(1<<n)
    for s in range(1,1<<n):
        b = s & -s
        proj[s] = proj[s^b] | classes[b.bit_length()-1]
    core_rank = []
    for s in range(1<<len(w)):
        k = min(d,s.bit_count())
        if k == 3 and any(s & L == s for L in lines):
            k = 2
        core_rank.append(k)
    e = (1<<n)-1
    return [s.bit_count()-d+core_rank[proj[e^s]] for s in range(e+1)]

def weights(q, allowed):
    W = np.zeros((1<<q,3), dtype=np.int64)
    for s in range(1<<allowed):
        if s & (s>>1):
            continue
        v = ((1<<q)-1)^s
        u = v
        while True:
            W[u,s.bit_count()] += (-1)**((u^v).bit_count())
            if not u:
                break
            u = (u-1)&v
    return W

W = weights(4,4)
def screen(rank):
    e = len(rank)-1
    fs = np.array([s for s in range(e)
                   if all(rank[s|b]>rank[s] for b in bits(e^s))],dtype=np.int64)
    rr = np.array([rank[s] for s in fs])
    F = np.zeros((len(fs),16),dtype=np.int64)
    F[0,0] = 1
    for j in range(1,5):
        lo, hi = np.flatnonzero(rr<j), np.flatnonzero(rr==j)
        subs = (fs[hi,None] & fs[lo]) == fs[lo]
        b = 1<<(j-1)
        F[hi,b:2*b] = subs.astype(np.int64) @ F[lo,:b]
    keep = np.asarray(rank)[fs[:,None]|fs] < 5
    G = keep.astype(np.int64) @ (F @ W)
    assert np.min(G)>=0
    return [(int(k),tuple(map(int,g))) for k,g in zip(fs,G)]

records, counts, all_local = [], Counter(), Counter()
for n in range(5,9):
    d = n-5
    for m in range(n+1):
        if d == 0 and m == 0 or d == 1 and m == 1 or d == 2 and m >= 2:
            shapes = [()]
        elif d == 3 and m >= 3:
            shapes = [ls for ls in cores[m] if (1<<m)-1 not in ls]
        else:
            continue
        for ls in shapes:
            buckets = defaultdict(list)
            for size in range(m,n+1):
                for w in compositions(size,m):
                    if not isnew(buckets,m,ls,w):
                        continue
                    r = make_rank(n,d,ls,w)
                    if any(r[(1<<i)|(1<<j)]!=2 for i,j in combinations(range(n),2)):
                        continue
                    assert r[-1]==5 and r[0]==0
                    rows = screen(r)
                    if n==5:
                        assert dict(rows)[15]==(0,1,8)
                    counts[n]+=1
                    localbest = None
                    for k,g in rows:
                        all_local[g]+=1
                        a,b,c = g
                        if not sum(g):
                            continue
                        score = Fraction(36*a-6*b+c,36*sum(g))
                        rec = (score, -k, g)
                        if localbest is None or rec>localbest:
                            localbest=rec
                    score,negk,g=localbest
                    records.append((score,n,ls,w,-negk,g))
records.sort(key=lambda R:(-R[0],-R[1],R[2],R[3],R[4]))
nonzero = [g for g in all_local if any(g)]
def cuts(polys):
    return [str(-Fraction(i,den)) for den in range(1,31) for i in range(1,den+1)
            if Fraction(i,den).denominator==den and
            all(a*den*den-b*i*den+c*i*i<0 for a,b,c in polys)]
print("simple seeds by n",dict(counts),"seed-flat pairs",sum(all_local.values()),
      "zero",all_local[(0,0,0)],"distinct nonzero triples",len(nonzero))
print("36S(-1/6) positive / zero among nonzero",
      sum(all_local[g] for g in nonzero if 36*g[0]-6*g[1]+g[2]>0),
      sum(all_local[g] for g in nonzero if 36*g[0]-6*g[1]+g[2]==0))
print("universal strict cuts through denominator 30",cuts(nonzero))
print("best score levels (# nonisomorphic seeds at each):",
      Counter(R[0] for R in records).most_common(0) or
      [(str(v),sum(R[0]==v for R in records)) for v in sorted({R[0] for R in records},reverse=True)[:5]])
print("leaders: (score,n,dual nontrivial line masks,class sizes,K mask,(A,B,C)); loops last")
for rec in records[:10]:
    print(rec)
```
