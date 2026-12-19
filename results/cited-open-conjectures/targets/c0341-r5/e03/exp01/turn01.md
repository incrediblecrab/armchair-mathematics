```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np

def core_data(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    ei = {e:i for i,e in enumerate(E)}
    def edge(u,v):
        return ei[tuple(sorted((u,v)))]
    cycles = []
    def walk(root, path, mask):
        u = path[-1]
        for v in G[u]:
            if v == root and len(path) >= 3 and path[1] < u:
                cycles.append(mask | (1 << edge(u,v)))
            elif v > root and v not in path:
                walk(root, path+[v], mask | (1 << edge(u,v)))
    for u in G:
        walk(u,[u],0)
    assert len(cycles) == len(set(cycles))
    perms = [tuple(1 << edge(p[u],p[v]) for u,v in E)
             for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    seen, reps = set(), []
    for p in range(1 << len(E)):
        if p in seen:
            continue
        selected = [i for i in range(len(E)) if p >> i & 1]
        orbit = {sum(f[i] for i in selected) for f in perms}
        seen.update(orbit)
        reps.append((p,len(orbit)))
    assert sum(s for _,s in reps) == 1 << len(E)
    return E, cycles, reps

@lru_cache(None)
def splits(free, deficit):
    bits = [1 << i for i in range(free.bit_length()) if free >> i & 1]
    result = []
    for t in combinations_with_replacement(bits, deficit):
        # First free coordinate at which the additional mass reaches deficit.
        # All earlier free coordinates are now fixed exactly.
        a = b = c = 0
        for bit in t:
            c |= b & bit
            b |= a & bit
            a |= bit
        result.append((a,b,c,free & (t[-1]-1)))
    return result

def minimal_lengths(m, cycles, parity, k):
    base = tuple(2-(parity >> i & 1) for i in range(m))
    constraints = []
    for h in cycles:
        z = 2*h.bit_count() - (parity & h).bit_count()
        if z%2 and z < 2*k+3:
            constraints.append((h,(2*k+3-z)//2))
    constraints.sort(key=lambda t:(t[0].bit_count(),-t[1],t[0]))
    def gen(start, a,b,c, fixed):
        # a,b,c are bitplanes for increment >=1, >=2, >=3, in two-edge units.
        for j in range(start,len(constraints)):
            h,r = constraints[j]
            d = r-(a&h).bit_count()-(b&h).bit_count()-(c&h).bit_count()
            if d > 0:
                for x,y,z,f in splits(h & ~fixed,d):
                    yield from gen(j+1, a|x, b|y|(a&x),
                                   c|z|(a&y)|(b&x), fixed|f)
                return
        need = a
        for h,r in constraints:
            if need & h and (a&h).bit_count()+(b&h).bit_count()+(c&h).bit_count()==r:
                need &= ~h
        if not need:
            yield tuple(base[i]+2*((a>>i&1)+(b>>i&1)+(c>>i&1)) for i in range(m))
    yield from gen(0,0,0,0,0)

def cyclic_tables(n,E,k):
    q = 2*k+1
    # All cycle labels up to rotation at vertex 0 and reflection at vertex 1.
    t = np.arange((k+1)*q**(n-2),dtype=np.int32)
    lab = [np.zeros(len(t),dtype=np.int8), (t%(k+1)).astype(np.int8)]
    t //= k+1
    for _ in range(2,n):
        lab.append((t%q).astype(np.int8))
        t //= q
    palette = [sum(1 << ((j+2*i)%q) for i in range(k)) for j in range(q)]
    tables = []
    for u,v in E:
        delta = (lab[v]-lab[u])%q
        even = np.where(delta%2==0,delta,q-delta)
        odd = q-even
        for j in range(q):
            c = (palette[0]&palette[j]).bit_count()
            assert 2*(k-c) == (j if j%2==0 else q-j) and 2*c+1 == q-2*(k-c)
        tables.append([int.from_bytes(np.packbits((odd if L%2 else even)<=L,
                                                   bitorder='little').tobytes(),'little')
                       for L in range(2*k+3)])
    return tables

def kneser_solver(n,E,k):
    masks = [sum(1<<j for j in t) for t in combinations(range(2*k+1),k)]
    full = (1<<len(masks))-1
    compat = [[sum(1<<b for b,B in enumerate(masks)
                   if (2*(A&B).bit_count()+1 if L%2 else
                       2*(k-(A&B).bit_count())) <= L)
               for A in masks] for L in range(2*k+3)]
    def solve(lengths):
        adj = [[] for _ in range(n)]
        for (u,v),L in zip(E,lengths):
            adj[u].append((v,L))
            adj[v].append((u,L))
        def dfs(dom,left):
            if not left:
                return True
            u = min(left,key=lambda v:dom[v].bit_count())
            rest = left-{u}
            opts = dom[u]
            while opts:
                bit = opts & -opts
                opts ^= bit
                j = bit.bit_length()-1
                nxt = dom.copy()
                for v,L in adj[u]:
                    if v in rest:
                        nxt[v] &= compat[L][j]
                        if not nxt[v]:
                            break
                else:
                    if dfs(nxt,rest):
                        return True
            return False
        return dfs([1]+[full]*(n-1),set(range(n)))
    return solve

graphs = [('prism',nx.circular_ladder_graph(3)), ('cube',nx.cubical_graph()),
          ('octahedron',nx.octahedral_graph())]
start = monotonic()
for k in (2,3):
    for name,G in graphs:
        E,cycles,reps = core_data(G)
        n,m = len(G),len(E)
        tab = cyclic_tables(n,E,k)
        kneser = kneser_solver(n,E,k)
        print('START',name,k,'edges',E,'simple cycles',len(cycles),
              'parity orbits',len(reps),flush=True)
        total = labelled = noncyclic = unresolved = 0
        example = None
        for i,(parity,mult) in enumerate(reps):
            for L in minimal_lengths(m,cycles,parity,k):
                total += 1
                labelled += mult
                order = sorted(range(m),key=L.__getitem__)
                viable = tab[order[0]][L[order[0]]]
                for e in order[1:]:
                    viable &= tab[e][L[e]]
                    if not viable:
                        break
                if viable:
                    continue
                noncyclic += 1
                if not kneser(L):
                    unresolved += 1
                    if example is None:
                        example = L
                        print('NEEDS RATIONAL LP',name,k,L,flush=True)
            if monotonic()-start > 255:
                print('PARTIAL',name,k,'completed parity orbits',i+1,'of',len(reps),
                      'minimal',total,'labelled',labelled,'noncyclic',noncyclic,
                      'unresolved',unresolved,flush=True)
                raise SystemExit
        print('DONE',name,k,'minimal',total,'labelled',labelled,'noncyclic',noncyclic,
              'unresolved',unresolved,'seconds',round(monotonic()-start,2),flush=True)
```
