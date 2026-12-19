```python
from itertools import combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
import networkx as nx

# Independent check: grow the forest from unlabelled trees and test its
# edge sizes by tree DP, without enumerating unused-zero allocations.
# Internal arcs and even the gate placement can vary between witnesses.
V = range(7)
F = 127
pc = int.bit_count
bits = [tuple(i for i in V if m & (1 << i)) for m in range(128)]

def tree_types():
    types = {}
    for n in range(2, 11):
        for t in nx.nonisomorphic_trees(n):
            leaves = [v for v in t if t.degree(v) == 1]
            if n + 2 * len(leaves) > 10:
                continue
            assert len(leaves) == 2 or (n, len(leaves)) == (4, 3)
            root = leaves[0] if len(leaves) == 2 else max(t, key=t.degree)
            dist = nx.single_source_shortest_path_length(t, root)
            for c in range(2):
                col = {v: (dist[v] + c) % 2 for v in t}
                key = (("P", n, c if n % 2 else 0) if len(leaves) == 2
                       else ("K", n, c))
                if key in types:
                    continue
                parts = [[v for v in t if col[v] == j] for j in (0, 1)]
                edges = [(i, j) for i,u in enumerate(parts[0])
                         for j,v in enumerate(parts[1]) if t.has_edge(u,v)]
                types[key] = (len(parts[0]), len(parts[1]), edges)
    return types

def heavy_forests():
    types = tree_types()
    for names in combinations_with_replacement(sorted(types), 3):
        a = b = 0
        edges, components = [], []
        for name in names:
            m,n,es = types[name]
            components.append(tuple(range(len(edges), len(edges)+len(es))))
            edges.extend((a+i,b+j) for i,j in es)
            a,b = a+m,b+n
        if a == b == 7:
            yield names, edges, components

def summaries(E):
    H = [0]*7
    for a,b in E:
        H[a] |= 1 << b
    U, need = [], []
    for m in range(128):
        u = 0
        for i in bits[m]:
            u |= H[i]
        U.append(u)
        need.append(max([pc(m)+3-pc(u) if m else 0] +
                        [need[m ^ (1<<i)] for i in bits[m]]))
    return H,U,need

def reverse(E):
    return [(b,a) for a,b in E]

def margins(d,m):
    return tuple(sorted(d[i] for i in bits[m]))

def gate_options(E):
    H,U,nI = summaries(E)
    T,W,nJ = summaries(reverse(E))
    dr,dc = [4-pc(h) for h in H],[4-pc(t) for t in T]
    rt = sum(1<<v for v in V if pc(H[v]) == 2)
    rh = sum(1<<v for v in V if pc(T[v]) == 2)
    groups = defaultdict(set)
    for i in range(128):
        for j in range(128):
            if U[i] & j:
                continue
            legal = not (i and j) or ((not rt or rt == i) and (not rh or rh == j))
            groups[pc(i),pc(j)].add((nI[i],nJ[j],pc(U[i]),pc(W[j]),
                                     margins(dr,i),margins(dr,F^i),
                                     margins(dc,j),margins(dc,F^j),legal))
    return groups

@lru_cache(None)
def block_ok(r1,r0,c1,c0):
    # All row-subset min-cut inequalities for a binary matrix with
    # prescribed margins, zero on the rectangle r1 x c1.
    rows = r1+r0
    assert sum(rows) == sum(c1+c0)
    special = (1<<len(r1))-1
    for m in range(1,128):
        free, total = pc(m & ~special),pc(m)
        if sum(rows[i] for i in bits[m]) > (
            sum(min(c,free) for c in c1) + sum(min(c,total) for c in c0)
        ):
            return False
    return True

def cut_sizes(E, options):
    H,U,nh = summaries(E)
    T,W,nt = summaries(reverse(E))
    dy,dx = [5-pc(h) for h in H],[5-pc(t) for t in T]
    ym = [(margins(dy,m),margins(dy,F^m)) for m in range(128)]
    xm = [(margins(dx,m),margins(dx,F^m)) for m in range(128)]
    sz = [[set() for e in E] for level in range(4)]
    for A in range(1,128):                 # Y rows on the left
        for B in range(1,128):             # X columns on the right
            v = U[A] & B
            if pc(v) != 1:
                continue
            b = v.bit_length()-1
            u = W[B] & A
            if pc(u) != 1:
                continue
            a = u.bit_length()-1
            e = E.index((a,b))
            ap,bp = A^u,B^v
            for i in range(max(0,5-pc(B)),8-pc(B)):
                j = 12-pc(A)-pc(B)-i
                s = pc(A)+i
                if not (0 <= j <= 7 and 2 <= s <= 10):
                    continue
                if nh[A] > 7-j or nt[B] > 7-i:
                    continue
                for ni,nj,gi,gj,ri,ro,cj,co,legal in options.get((i,j),()):
                    if ni > 7-pc(B) or nj > 7-pc(A):
                        continue
                    sz[0][e].add(s)
                    # In B=I+A(D), the nonpivot rows of L must cover
                    # every column outside R; transpose for R minus its pivot.
                    if pc((F^B) & ~U[ap]) > sum(ri):
                        continue
                    if 7-j-gi > sum(ym[ap][0]):
                        continue
                    if pc((F^A) & ~W[bp]) > sum(cj):
                        continue
                    if 7-i-gj > sum(xm[bp][0]):
                        continue
                    sz[1][e].add(s)
                    if not block_ok(ri,ro,*xm[B]) or not block_ok(cj,co,*ym[A]):
                        continue
                    sz[2][e].add(s)
                    if legal:
                        sz[3][e].add(s)
                        break
    return sz

def tree_ok(E,es,allowed):
    adj = defaultdict(list)
    for e in es:
        a,b = E[e]
        adj[a].append((7+b,e))
        adj[7+b].append((a,e))
    def residual(v,parent):
        cap = 7 if len(adj[v]) == 1 else 9
        for w,e in adj[v]:
            if w == parent:
                continue
            rem = residual(w,v)
            # Charge at the Y line is |R|-1, at the X line |L|-1.
            cost = [11-s if v < 7 else s-1 for s in allowed[e]]
            possible = [c for c in cost if 10-c <= rem]
            if not possible:
                return -1000
            cap -= min(possible)
        return cap
    return residual(min(adj),-1) >= 0

g0 = [(0,0),(1,1),(2,2)]
gates = {k:gate_options(g0+[z]) for k,z in
         [('matching',(3,3)),('tail',(0,3)),('head',(3,0)),('both',(0,1))]}
counts = defaultdict(Counter)
print("Levels: 0 expansion; 1 also nonpivot coverage; 2 also exact internal margins;"
      " 3 also mixed endpoint rule. '-' means survives all four.",flush=True)
for names,E,cs in heavy_forests():
    allsz = [[set() for e in E] for level in range(4)]
    results = {}
    def record(label,sz):
        fails = [tuple(k for k,es in enumerate(cs) if not tree_ok(E,es,lvl))
                 for lvl in sz]
        for k,f in enumerate(fails):
            counts[label][k] += int(not f)
        results[label] = (next((k for k,f in enumerate(fails) if f),'-'),fails[-1])
    for g,options in gates.items():
        sz = cut_sizes(E,options)
        record(g,sz)
        for k in range(4):
            for e in range(len(E)):
                allsz[k][e].update(sz[k][e])
    record('gate type free per edge',allsz)
    print(names,results,flush=True)
print("Surviving oriented forests at each level:",
      {g:[c[k] for k in range(4)] for g,c in counts.items()})
```
