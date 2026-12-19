```python
from collections import Counter
from itertools import product
from functools import lru_cache
import json
import tempfile
import networkx as nx

def tree_key(G, color):
    def rooted(v, p):
        return (color[v], tuple(sorted(rooted(w, v) for w in G[v] if w != p)))
    return min(rooted(v, None) for v in nx.center(G))

types = [(1, 0, (0,)), (0, 1, ())]
for n in range(2, 12):
    for G in nx.nonisomorphic_trees(n):
        co = nx.bipartite.color(G)
        seen = set()
        for flip in range(2):
            c = {v: co[v] ^ flip for v in G}
            key = tree_key(G, c)
            if key in seen:
                continue
            seen.add(key)
            A, B = ([v for v in G if c[v] == z] for z in range(2))
            types.append((len(A), len(B), tuple(
                sum(1 << j for j, v in enumerate(B) if G.has_edge(u, v)) for u in A)))
types.sort(key=lambda x: (x[0] + x[1], x))

def forests(r, s, h):
    def rec(a, b, k, i, rows, shift):
        if not k:
            if a == b == 0:
                yield rows
            return
        for z in range(i, len(types)):
            x, y, T = types[z]
            if (x+y)*k > a+b:
                break
            if x <= a and y <= b:
                yield from rec(a-x, b-y, k-1, z, rows+tuple(t << shift for t in T), shift+y)
    yield from rec(r, s, r+s-h, 0, (), 0)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def tr(F, s):
    return tuple(sum(((v >> j) & 1) << i for i,v in enumerate(F)) for j in range(s))

# Option = (high row mask, high column mask, number of low rows,
#           number of low columns). The three disjoint low-low entries
# can be put on a fixed diagonal by independent low-copy relabelings.
def shores(F, s, h):
    r = len(F)
    deg = [x.bit_count() for x in F]
    unions = [0]*(1 << r)
    multi = [0]*(1 << r)
    deficiency = [-100]*(1 << r)
    for I in range(1, 1 << r):
        b = I & -I
        K = I ^ b
        row = F[b.bit_length()-1]
        N = unions[I] = unions[K] | row
        multi[I] = multi[K] | (unions[K] & row)
        t, j = I.bit_count(), N.bit_count()
        # At a tight shore I, every nonempty K inside I satisfies
        # |K| - |N_F(K)| <= |I| - |N_F(I)| by full-matrix expansion.
        deficiency[I] = max(t-j, max((deficiency[I ^ (1 << v)] for v in bits(I)), default=-100))
        if not (3 <= t and 1 <= j <= 3 and deficiency[I] == t-j):
            continue
        q = r - t - 3 + j
        if not 0 <= q <= r-t or 13-t < 2:
            continue
        if q and r-t < 3:
            continue
        if any(deg[v]+r-q < 5 for v in bits(I)):
            continue
        # All q missed low columns draw their mixed entries from outside I.
        # The total excess above degree five on this high shore is h-r-3.
        if 4*q-min(q,3) > h-r-3 + sum(5-deg[v] for v in range(r) if not (I >> v & 1)):
            continue
        singles = N & ~multi[I]
        for y in bits(singles):
            x = next(v for v in bits(I) if F[v] >> y & 1)
            if t == 3 and any(F[v] for v in bits(I ^ (1 << x))):
                continue
            J = (((1 << s)-1) ^ N) | (1 << y)
            yield (x,y), (I,J,0,q)

def screen(F, s, h):
    r = len(F)
    T = tr(F,s)
    E = [(x,y) for x,v in enumerate(F) for y in bits(v)]
    opts = {e:set() for e in E}
    for e,o in shores(F,s,h):
        opts[e].add(o)
    for (y,x),(J,I,b,a) in shores(T,r,h):
        opts[x,y].add((I,J,a,b))
    if not all(opts.values()):
        return 0
    demand = 11*h-2*(r*s-h)
    def cost(o):
        I,J,a,b = o
        return J.bit_count()+b-1, I.bit_count()+a-1
    while True:
        maximum = {e:max(a+b for I,J,a,b in opts[e]) for e in E}
        total = sum(maximum.values())
        if total < demand:
            return 1
        mincost = {e:tuple(map(min, zip(*(cost(o) for o in opts[e])))) for e in E}
        rowmin = [sum(mincost[e][0] for e in E if e[0]==x) for x in range(r)]
        colmin = [sum(mincost[e][1] for e in E if e[1]==y) for y in range(s)]
        if (max(rowmin)>10 or max(colmin)>10 or
            sum(10-v for v in rowmin)<h-r-3 or sum(10-v for v in colmin)<h-s-3):
            return 2
        changes = {}
        for e in E:
            x,y = e
            kept = set()
            for o in opts[e]:
                I,J,a,b = o
                cr,cc = cost(o)
                if (total-maximum[e]+a+b < demand or
                    rowmin[x]-mincost[e][0]+cr>10 or colmin[y]-mincost[e][1]+cc>10):
                    continue
                feasible = True
                for f in E:
                    if f == e:
                        continue
                    if f[0] == x:
                        feasible = any(not (J & P) for M,P,c,d in opts[f])
                    elif f[1] == y:
                        feasible = any(not (I & M) for M,P,c,d in opts[f])
                    if not feasible:
                        break
                if feasible:
                    kept.add(o)
            if not kept:
                return 3
            if kept != opts[e]:
                changes[e] = kept
        if not changes:
            return 4
        opts.update(changes)

saved = {}
for r,s,h in [(7,8,11),(7,8,12),(6,9,12)]:
    counts, plant = Counter(), Counter()
    survivors = []
    for F in forests(r,s,h):
        result = screen(F,s,h)
        counts[result] += 1
        T = tr(F,s)
        if T.count(0)>=2 and any(x.bit_count()==1 for x in T):
            plant[result] += 1
        if result == 4:
            survivors.append(F)
    saved[f"{r},{s},{h}"] = survivors
    print((r,s,h), "first rejection: 0=no shore, 1=low-copy demand, 2=endpoint budget,"
          " 3=incompatible options, 4=survived", sorted(counts.items()),
          "plant-compatible forest counts", sorted(plant.items()), flush=True)
with tempfile.NamedTemporaryFile(mode="w", prefix="joint15_", suffix=".json", delete=False) as f:
    json.dump(saved,f)
    print("surviving forest row masks:", f.name)
```
