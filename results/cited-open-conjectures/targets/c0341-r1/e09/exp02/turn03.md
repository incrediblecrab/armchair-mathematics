```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def edge(u,v):
    return min(u,v),max(u,v)

G = nx.icosahedral_graph()
G.remove_edge(0,1)
R = (0,5,1,8)
rim = {edge(R[i],R[(i+1)%4]) for i in range(4)}
E = sorted({edge(a,b) for a,b in G.edges} - rim)
assert len(E)==25 and all(len(set(e)&set(R))<2 for e in E)
J = {e:i for i,e in enumerate(E)}
colors = tuple(sum(1<<v for v in s) for s in it.combinations(range(5),2))
def T(j,d):
    return 3*j+d  # d=1,2,3 is the shorter of the two paths

# Independently generate the forbidden partial assignments from simple cycles.
bad = set()
ncycles = Counter()
for n in (3,4,5):
    for verts in it.combinations(sorted(G),n):
        for perm in it.permutations(verts[1:]):
            if perm[0]>perm[-1]:
                continue
            p = (verts[0],)+perm
            es = [edge(p[i],p[(i+1)%n]) for i in range(n)]
            if not all(G.has_edge(*e) for e in es):
                continue
            ncycles[n] += 1
            q = sorted(J[e] for e in es if e not in rim)
            for vals in it.product((1,2,3),repeat=len(q)):
                if n-len(q)+sum(vals) in (3,5):
                    bad.add(frozenset(T(j,d) for j,d in zip(q,vals)))
minimal = []
for m in sorted(bad,key=lambda s:(len(s),sorted(s))):
    if not any(z<=m for z in minimal):
        minimal.append(m)
cnf0 = [[-x for x in sorted(m)] for m in minimal]
for j in range(len(E)):
    block = [T(j,d) for d in (1,2,3)]
    cnf0.append(block)
    cnf0.extend([-a,-b] for a,b in it.combinations(block,2))
print('short core cycles',sorted(ncycles.items()),'forbidden cylinders',
      len(bad),'irredundant',len(minimal),flush=True)

order = (2,6,3,4,7,9,10,11)
assert set(order)==set(G)-set(R)
def inverse(rs):
    # A table entry represents existence of an extension to eliminated vertices.
    # An extending assignment forces the root true. Conversely the exact tables
    # always satisfy the implications, so root=false recognizes nonextension.
    F = list(cnf0)
    fixed = dict(zip(R,rs))
    tables = []
    top = 3*len(E)
    for j,(u,v) in enumerate(E):
        sc = tuple(x for x in (u,v) if x not in fixed)
        tab = {}
        for vals in it.product(colors,repeat=len(sc)):
            h = fixed | dict(zip(sc,vals))
            t = (h[u]&h[v]).bit_count()
            tab[vals] = (-T(j,2),-T(j,1),T(j,2))[t]
        tables.append((sc,tab))
    memo = {}
    for x in order:
        touched = [(s,t) for s,t in tables if x in s]
        tables = [(s,t) for s,t in tables if x not in s]
        bag = tuple(sorted(set.union(*(set(s) for s,t in touched))-{x}))
        axes = bag+(x,)
        look = [(tuple(axes.index(y) for y in s),t) for s,t in touched]
        tab = {}
        for vals in it.product(colors,repeat=len(bag)):
            terms = set()
            for a in colors:
                z = vals+(a,)
                t = tuple(sorted({tbl[tuple(z[i] for i in ids)] for ids,tbl in look}))
                if not any(-l in t for l in t):
                    terms.add(t)
            key = tuple(sorted(terms))
            if len(key)==1 and len(key[0])==1:
                out = key[0][0]
            elif key in memo:
                out = memo[key]
            else:
                top += 1
                memo[key] = out = top
                F.extend([out]+[-l for l in t] for t in key)
            tab[vals] = out
        tables.append((bag,tab))
    assert len(tables)==1 and tables[0][0]==()
    F.append([-tables[0][1][()]])
    return F,top

def independent_check(ds,rs):
    # Ordinary fixed-assignment list coloring, no elimination.
    C = []
    def X(v,i): return 1+10*v+i
    for v in G:
        C.append([X(v,i) for i in range(10)])
    for v,c in zip(R,rs):
        C.append([X(v,colors.index(c))])
    for (u,v),d in zip(E,ds):
        for i,a in enumerate(colors):
            for j,b in enumerate(colors):
                if (a&b).bit_count() not in ({0},{1,2},{0,1})[d-1]:
                    C.append([-X(u,i),-X(v,j)])
    with Solver(name='g3',bootstrap_with=C) as S:
        assert not S.solve()
    expanded = nx.Graph()
    expanded.add_edges_from(rim)
    for j,((u,v),d) in enumerate(zip(E,ds)):
        for length in (d,7-d):
            nx.add_path(expanded,[u]+[(j,length,i) for i in range(1,length)]+[v])
    assert nx.check_planarity(expanded)[0]
    for v in expanded:
        frontier = {v}
        for h in range(1,6):
            frontier = {y for x in frontier for y in expanded[x]}
            if h%2:
                assert v not in frontier

for rs in [(3,12,3,12),(3,12,17,12),(3,12,3,20)]:
    F,n = inverse(rs)
    print('testing overlaps',((rs[0]&rs[2]).bit_count(),(rs[1]&rs[3]).bit_count()),
          'vars',n,'clauses',len(F),flush=True)
    for engine in ('g4','cadical195'):
        start = time.monotonic()
        try:
            S = Solver(name=engine,bootstrap_with=F)
        except Exception as e:
            print('solver unavailable:',engine,type(e).__name__,flush=True)
            continue
        with S:
            S.conf_budget(1800000)
            ans = S.solve_limited()
            print(engine,'unrestricted eligible disk missing state:',ans,'conflicts',
                  S.accum_stats()['conflicts'],'sec',round(time.monotonic()-start,2),flush=True)
            if ans is True:
                pos = set(S.get_model())
                ds = [next(d for d in (1,2,3) if T(j,d) in pos) for j in range(25)]
                independent_check(ds,rs)
                print('verified disk',R,list(zip(E,ds)),flush=True)
            if ans is not None:
                break
```
