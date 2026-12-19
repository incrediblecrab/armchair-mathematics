```python
from fractions import Fraction as F
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def setup(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    idx = {e:i for i,e in enumerate(E)}
    def edge(u,v):
        return idx[min(u,v),max(u,v)]
    cycles = []
    def walk(path,used):
        for v in G[path[-1]]:
            if v == path[0] and len(path)>=3 and path[1]<path[-1]:
                cycles.append(tuple(sorted(used+[edge(path[-1],v)])))
            elif v>path[0] and v not in path:
                walk(path+[v],used+[edge(path[-1],v)])
    for u in G:
        walk([u],[])
    group = [tuple(edge(g[u],g[v]) for u,v in E)
             for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    return E, cycles, group

def minima(base,cycles,girth):
    cons = []
    for C in cycles:
        t = sum(base[e] for e in C)
        if t%2 and t<girth:
            cons.append((C,(girth-t)//2))
    cons.sort(key=lambda z:(len(z[0]),-z[1],z[0]))
    rows = [C for C,d in cons]
    deficit = [d for C,d in cons]
    byedge = [[i for i,C in enumerate(rows) if e in C] for e in range(len(base))]
    inc = [0]*len(base)
    def search(j,frozen):
        while j<len(rows) and deficit[j]<=0:
            j+=1
        if j==len(rows):
            if all(not x or any(deficit[i]==0 for i in byedge[e])
                   for e,x in enumerate(inc)):
                yield tuple(b+2*x for b,x in zip(base,inc))
            return
        # The first edge on this deficient cycle that will increase is unique.
        for e in rows[j]:
            if frozen>>e&1:
                continue
            inc[e]+=1
            for i in byedge[e]:
                deficit[i]-=1
            yield from search(j,frozen)
            for i in byedge[e]:
                deficit[i]+=1
            inc[e]-=1
            frozen |= 1<<e
    yield from search(0,0)

def coloring_tools(n,E,k):
    q = 2*k+1
    masks = [sum(1<<j for j in c) for c in combinations(range(q),k)]
    cycle_masks = [sum(1<<((h+2*j)%q) for j in range(k)) for h in range(q)]
    def required(A,B,L):
        c = (A&B).bit_count()
        return 2*c+1 if L%2 else 2*(k-c)
    t = np.arange((k+1)*q**(n-2),dtype=np.int32)
    labs = [np.zeros(t.size,dtype=np.int8),(t%(k+1)).astype(np.int8)]
    t //= k+1
    for _ in range(n-2):
        labs.append((t%q).astype(np.int8))
        t //= q
    tab = []
    for u,v in E:
        delta = (labs[v]-labs[u])%q
        edge_tab = []
        for L in range(q+2):
            ok = np.array([required(cycle_masks[0],B,L)<=L for B in cycle_masks])
            edge_tab.append(int.from_bytes(np.packbits(ok[delta],bitorder='little').tobytes(),'little'))
        tab.append(edge_tab)
    comp = [[sum(1<<i for i,B in enumerate(masks) if required(A,B,L)<=L)
             for A in masks] for L in range(q+2)]
    def solve(L):
        order = sorted(range(len(E)),key=L.__getitem__)
        hit = tab[order[0]][L[order[0]]]
        for e in order[1:]:
            hit &= tab[e][L[e]]
            if not hit:
                break
        if hit:
            j = (hit&-hit).bit_length()-1
            B = [cycle_masks[a[j]] for a in labs]
            cyclic = True
        else:
            adj = [[] for _ in range(n)]
            for (u,v),d in zip(E,L):
                adj[u].append((v,d))
                adj[v].append((u,d))
            def extend(dom,left):
                if not left:
                    return [masks[x.bit_length()-1] for x in dom]
                u = min(left,key=lambda v:dom[v].bit_count())
                rest = left-{u}
                choices = dom[u]
                while choices:
                    bit = choices&-choices
                    choices ^= bit
                    nxt = dom.copy()
                    nxt[u] = bit
                    for v,d in adj[u]:
                        if v in rest:
                            nxt[v] &= comp[d][bit.bit_length()-1]
                            if not nxt[v]:
                                break
                    else:
                        ans = extend(nxt,rest)
                        if ans is not None:
                            return ans
            B = extend([1]+[(1<<len(masks))-1]*(n-1),set(range(n)))
            cyclic = False
        assert B and all(b.bit_count()==k for b in B)
        assert all(required(B[u],B[v],d)<=d for (u,v),d in zip(E,L))
        return cyclic,tuple(B)
    return solve

graphs = [('prism',nx.circular_ladder_graph(3)),('cube',nx.cubical_graph()),
          ('octahedron',nx.octahedral_graph())]
smallest = None
for name,G in graphs:
    E,cycles,group = setup(G)
    m = len(E)
    for k in (2,3):
        solve = coloring_tools(len(G),E,k)
        seen = set()
        reps = raw = orbits = noncyclic = 0
        for p in range(1<<m):
            if p in seen:
                continue
            reps+=1
            ones = [i for i in range(m) if p>>i&1]
            images = [sum(1<<a[i] for i in ones) for a in group]
            seen.update(images)
            stab = [a for a,b in zip(group,images) if b==p]
            base = [2-(p>>i&1) for i in range(m)]
            done = set()
            count = 0
            for L in minima(base,cycles,2*k+3):
                count+=1
                if L in done:
                    continue
                done.update(tuple(L[e] for e in a) for a in stab)
                orbits+=1
                cyclic,B = solve(L)
                if not cyclic:
                    noncyclic+=1
                    N = len(G)+sum(L)-m
                    item = (N,name,L,B,len(G),E,cycles)
                    if smallest is None or item[:3]<smallest[:3]:
                        smallest=item
            assert len(done)==count
            raw+=count
        print(name,k,'parity orbits',reps,'minimal before/after length symmetry',
              raw,orbits,'noncyclic after symmetry',noncyclic,flush=True)

N,name,L,B,n,E,cycles = smallest
H = nx.empty_graph(n)
v = n
for (a,b),d in zip(E,L):
    nx.add_path(H,[a]+list(range(v,v+d-1))+[b])
    v+=d-1
assert v==N and nx.check_planarity(H)[0]
og = min(s for C in cycles if (s:=sum(L[e] for e in C))%2)
classes = list(nx.find_cliques(nx.complement(H)))
M = np.zeros((N,len(classes)),dtype=np.int8)
for i,I in enumerate(classes):
    M[I,i]=1
res = linprog(np.ones(len(classes)),A_ub=-M,b_ub=-np.ones(N),method='highs')
assert res.success
primal = [F(float(x)).limit_denominator(100000) for x in res.x]
dual = [F(float(-x)).limit_denominator(100000) for x in res.ineqlin.marginals]
assert min(primal)>=0 and min(dual)>=0 and sum(primal)==sum(dual)
assert all(sum(primal[i] for i in np.flatnonzero(M[v]))>=1 for v in range(N))
scale = lcm(*(x.denominator for x in dual))
w = [int(x*scale) for x in dual]
A = max(sum(w[v] for v in I) for I in classes)
assert A==scale
print('Smallest noncyclic example:',name,'n',N,'edges',E,'lengths',L,'branch masks',B,
      'odd girth',og,'exact chi_f',sum(dual),'w',w,'W',sum(w),'A',A)
```
