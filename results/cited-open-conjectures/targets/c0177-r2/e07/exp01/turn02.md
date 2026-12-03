```python
from itertools import permutations, combinations, product, chain
from collections import Counter
import random, shutil, time
import networkx as nx
from pysat.solvers import Solver

V = tuple(range(6))
pairs = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(pairs)}
def eid(u,v):
    return idx[tuple(sorted((u,v)))]
perms = [(p, tuple(eid(p[u],p[v]) for u,v in pairs)) for p in permutations(V)]
triples = [tuple(eid(u,v) for u,v in combinations(T,2)) for T in combinations(V,3)]
def generate(i, rem, a):
    if i == 15:
        if not any(rem) and max(a) >= 2 and all(sum(a[j] for j in T) <= 5 for T in triples):
            yield tuple(a)
        return
    u,v = pairs[i]
    lo = max(0, rem[u]-3*(5-v))
    for k in range(lo, min(3,rem[u],rem[v])+1):
        rem[u] -= k
        rem[v] -= k
        a.append(k)
        yield from generate(i+1,rem,a)
        a.pop()
        rem[u] += k
        rem[v] += k

orders = [(0,)+s for s in permutations(range(1,5)) if s[0]<s[-1]]
order_sets = [frozenset(tuple(sorted((q[j-1],q[j]))) for j in range(5)) for q in orders]
fixed = {t:sum(frozenset(tuple(sorted((t[u],t[v]))) for u,v in C)==C for C in order_sets)
         for t in permutations(range(5))}
def prepare(a):
    ends = [[(i,k) for i,e in enumerate(pairs) if v in e for k in range(a[i])] for v in V]
    assert all(len(e)==5 for e in ends)
    return ends, [{e:i for i,e in enumerate(row)} for row in ends]

def orbit_count(a, aut, ends, pos):
    choices = [tuple(permutations(range(m))) for m in a]
    numerator = denom = 0
    for p, q in aut:
        cycles = []
        used = set()
        for v in V:
            if v not in used:
                C = []
                while v not in used:
                    C.append(v)
                    used.add(v)
                    v = p[v]
                cycles.append(C)
        cycles.sort(key=len)
        for kmap in product(*choices):
            denom += 1
            nfix = 1
            for C in cycles:
                t = (0,1,2,3,4)
                for v in C:
                    shift = [pos[p[v]][q[i],kmap[i][k]] for i,k in ends[v]]
                    t = tuple(shift[j] for j in t)
                nfix *= fixed[t]
                if not nfix:
                    break
            numerator += nfix
    assert numerator % denom == 0
    return numerator//denom, denom

def expand(a, pos, X):
    G = nx.Graph()
    G.add_nodes_from(range(30))
    for v,o in enumerate(X):
        G.add_edges_from((5*v+i,5*v+j) for i,j in order_sets[o])
    for i,(u,v) in enumerate(pairs):
        G.add_edges_from((5*u+pos[u][i,k],5*v+pos[v][i,k]) for k in range(a[i]))
    assert len(G.edges)==45 and nx.is_connected(G)
    return G

def certify_failure(G, D):
    def H(r):
        g = nx.Graph()
        g.add_nodes_from(G)
        g.add_edges_from((u,v) for u,v in combinations(G,2) if D[u][v]>r)
        return g
    ha,hb = H(2),H(3)
    print("NEGATIVE edges", sorted(G.edges()), flush=True)
    for B in chain([()], nx.enumerate_all_cliques(hb)):
        h = ha.subgraph(set(G)-set(B))
        for A in nx.find_cliques(h) if len(h) else [()]:
            R = G.subgraph(set(h)-set(A))
            C = next(c for c in nx.cycle_basis(R) if len(c)%2)
            print("B,A,C",sorted(B),sorted(A),C)
    raise SystemExit

def test(G):
    D = dict(nx.all_pairs_shortest_path_length(G))
    r = (1,1,2,3)
    var = lambda v,c: 1+4*v+c
    F = []
    for v in G:
        row = [var(v,c) for c in range(4)]
        F.append(row)
        F.extend([-x,-y] for x,y in combinations(row,2))
    for u,v in combinations(G,2):
        F.extend([-var(u,c),-var(v,c)] for c in range(4) if D[u][v]<=r[c])
    with Solver(name='g4', bootstrap_with=F) as s:
        for mode,ass in enumerate(([-var(v,3) for v in G], [])):
            if s.solve(assumptions=ass):
                plus = set(z for z in s.get_model() if z>0)
                c = [next(i for i in range(4) if var(v,i) in plus) for v in G]
                assert all(c[u]!=c[v] or D[u][v]>r[c[u]] for u,v in combinations(G,2))
                return mode
    certify_failure(G,D)

rng = random.Random(261033803)
seen, total, stats = set(), Counter(), Counter()
start = time.monotonic()
print("native tools", {x:shutil.which(x) for x in ('g++','clang++')}, flush=True)
for a in generate(0,[5]*6,[]):
    if a in seen:
        continue
    orbit = {tuple(a[i] for i in q) for _,q in perms}
    seen.update(orbit)
    aut = [(p,q) for p,q in perms if tuple(a[i] for i in q)==a]
    assert len(orbit)*len(aut)==720
    ends,pos = prepare(a)
    n,group = orbit_count(a,aut,ends,pos)
    sample = Counter()
    for _ in range(48):
        X = tuple(rng.randrange(12) for _ in V)
        sample[test(expand(a,pos,X))] += 1
    key = ''.join(map(str,a))
    print(key,"group",group,"expansion_orbits",n,"B_free/needs_B",sample[0],sample[1],flush=True)
    total[max(a)] += n
    stats[max(a),"skeletons"] += 1
    stats[max(a),"B-free"] += sample[0]
    stats[max(a),"needs-B"] += sample[1]
print("total_orbits",dict(total),"stats",dict(stats),"labelled_skeletons",len(seen),
      "seconds",round(time.monotonic()-start,2))
```
