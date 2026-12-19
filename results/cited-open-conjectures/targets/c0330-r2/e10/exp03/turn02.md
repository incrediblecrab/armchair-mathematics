```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import factorial, prod, comb
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(it):
    return sum(1 << i for i in it)

C = 511
pairs = list(combinations(range(9), 2))
fives = [(mask(t), t) for t in combinations(range(9), 5)]
I = [tuple(range(9,12)), tuple(range(12,15)), tuple(range(15,19))]
sizes = tuple(map(len,I))
plant = [p for p in pairs if p[0] < 5 and p[1] < 8]
opt = [p for p in pairs if p not in plant]
covers = defaultdict(list)
for z in range(2048):
    if z.bit_count() > 7: continue
    E = plant + [opt[j] for j in bits(z)]
    nbr8 = [i for i in range(5) if (i,8) in E]
    if nbr8 != list(range(len(nbr8))): continue
    H = nx.Graph()
    H.add_nodes_from(range(9))
    H.add_edges_from(E)
    bucket = covers[tuple(sorted(d for _,d in H.degree()))]
    if not any(nx.is_isomorphic(H,J) for J in bucket): bucket.append(H)

@lru_cache(None)
def centers(R):
    return [(s,t) for s,t in fives
            if all((R[i] | (1 << i)) & s == s for i in t)]

def copy(G):
    R = tuple(x & C for x in G[:9])
    tried = set()
    for s,(i,j,k,l,m) in centers(R):
        T = G[i] & G[j] & G[k] & G[l] & G[m]
        if T.bit_count() < 7 or T in tried: continue
        tried.add(T)
        groups = defaultdict(int)
        for v in bits(T): groups[G[v]&T] |= 1 << v
        equal = {v:group for group in groups.values() for v in bits(group)}
        @lru_cache(None)
        def walk(v,used):
            if used.bit_count() == 7: return True
            opts = G[v] & T & ~used
            while opts:
                b = opts & -opts
                w = b.bit_length()-1
                if walk(w,used|b): return True
                opts &= ~equal[w]
            return False
        for group in groups.values():
            b = group & -group
            if walk(b.bit_length()-1,b): return True
        walk.cache_clear()
    return False

def twins(R):
    cells = []
    for i in range(9):
        for cell in cells:
            j = cell[0]
            if ((R[i]^R[j]) & ~(1<<i | 1<<j)) == 0:
                cell.append(i)
                break
        else: cells.append([i])
    Q = nx.Graph()
    for x,g in enumerate(cells):
        Q.add_node(x, color=(len(g), bool(len(g)>1 and R[g[0]] & (1<<g[1]))))
        for y in range(x):
            if R[g[0]] & (1<<cells[y][0]): Q.add_edge(x,y)
    gm = nx.algorithms.isomorphism.GraphMatcher(Q,Q,node_match=lambda a,b:a==b)
    aut = sum(1 for _ in gm.isomorphisms_iter()) * prod(factorial(len(g)) for g in cells)
    return list(map(mask,cells)), factorial(9)//aut

def profile(R,O):
    G = list(R)+[0]*10
    for o,vs in zip(O,I):
        for v in vs: G[v] = C^o
        for i in bits(C^o): G[i] |= mask(vs)
    if copy(G): return None
    def add(i,j):
        assert not (G[i] >> j & 1)
        G[i] ^= 1<<j; G[j] ^= 1<<i
        r = copy(G)
        G[i] ^= 1<<j; G[j] ^= 1<<i
        return r
    ci = sum(len(vs) for o,vs in zip(O,I) for i in bits(o) if not add(i,vs[0]))
    cc = sum(not add(i,j) for i,j in pairs if not (R[i]>>j & 1))
    ii = 0
    for h in range(3):
        for k in range(h,3):
            if not add(I[h][0],I[k][int(h==k)]):
                ii += comb(sizes[h],2) if h==k else sizes[h]*sizes[k]
    return (ci,cc,ii)

freq = [Counter(),Counter()]
best = [{},{}]
for bucket in covers.values():
    for H in bucket:
        R = tuple(mask(H[i]) for i in range(9))
        U = mask(i for i in range(9) if R[i].bit_count()==8)
        cells, labelings = twins(R)
        e = H.number_of_edges()
        sub = [m for m in range(512) if m.bit_count()<=3 and
               all(any(not (s & ~(R[i] & ~m)) for s,t in centers(R)) for i in bits(m))]
        # Group only by permutations inside twin cells of this cover.
        # Accumulating each placement separately recovers labeled counts.
        placed = {}
        for a,b in combinations(sub,2):
            if (a|b).bit_count()>4: continue
            for c in sub:
                if c in (a,b) or max((a|c).bit_count(),(b|c).bit_count())>4: continue
                E = e+90-3*(a.bit_count()+b.bit_count())-4*c.bit_count()
                if E>92: continue
                key = tuple((x&t).bit_count() for t in cells
                            for x in (a,b,c,a&b,a&c,b&c,a&b&c))
                if key not in placed: placed[key] = [(a,b,c),E,0]
                placed[key][2] += 2*labelings
        for O,E,weight in placed.values():
            univ = int(bool(U & ~(O[0]|O[1]|O[2])))
            p = profile(R,O)
            freq[univ][p] += weight
            if p is None: continue
            for name,value in [('unrepaired CI',p[0]),('unrepaired total',sum(p))]:
                if name not in best[univ] or value < best[univ][name][0]:
                    best[univ][name] = (value,E,p,sorted(H.edges()),O)
for u,f in enumerate(freq):
    print("has universal:",bool(u),"labeled eligible:",sum(f.values()),
          "already contain target:",f[None])
    f.pop(None,None)
    print("all CI / all CC / all II / all three (separately):",
          [sum(w for p,w in f.items() if not p[j]) for j in range(3)],
          f[(0,0,0)])
    for key,v in best[u].items():
        print("minimum",key,"; value, edges, unrepaired (CI,CC,II), cover edges, omission masks:",v)
    print("most frequent unrepaired profiles:",f.most_common(5))
```
