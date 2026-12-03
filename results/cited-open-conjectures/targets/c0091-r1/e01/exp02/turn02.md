```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json
import tempfile
import networkx as nx
from pysat.solvers import Glucose4

# Rebuild the census, then test whether the four-colour obstructions survive
# with NO palette bound. Six boundary entries need at most six names, but
# interior vertices are allowed arbitrarily many additional colours.
parents = {4: [nx.complete_graph(4)]}

def generate(n):
    buckets = defaultdict(list)
    result = []
    def add(g):
        sig = tuple(sorted((nx.triangles(g, v),
                            tuple(sorted(nx.single_source_shortest_path_length(g, v).values())))
                           for v in g))
        if not any(nx.is_isomorphic(g, h) for h in buckets[sig]):
            buckets[sig].append(g)
            result.append(g)
    x, y = n-2, n-1
    for h in parents[n-2]:
        for (a,b), (c,d) in combinations(h.edges(), 2):
            g = h.copy()
            g.remove_edges_from([(a,b),(c,d)])
            g.add_edges_from([(a,x),(b,x),(c,y),(d,y),(x,y)])
            add(g)
    for k in range(4, (n-2)//2+1, 2):
        l = n-2-k
        for h in parents[k]:
            for j in parents[l]:
                base = nx.compose(h, nx.relabel_nodes(j,{v:k+v for v in j}))
                for a,b in h.edges():
                    for c,d in j.edges():
                        g = base.copy()
                        g.remove_edges_from([(a,b),(k+c,k+d)])
                        g.add_edges_from([(a,x),(b,x),(k+c,y),(k+d,y),(x,y)])
                        add(g)
    for h in parents.get(n-4, []):
        i,j,k,l = range(n-4,n)
        for a,b in h.edges():
            g = h.copy()
            g.remove_edge(a,b)
            g.add_edges_from([(a,i),(b,j),(i,k),(i,l),(j,k),(j,l),(k,l)])
            add(g)
    parents[n] = result

def canon(s):
    names = {}
    return tuple(names.setdefault(c,len(names)) for c in s)

def states(prefix=()):
    if len(prefix)==6:
        if all(prefix[i]!=prefix[i+3] for i in range(3)):
            yield prefix
        return
    for c in range(max(prefix,default=-1)+2):
        yield from states(prefix+(c,))

S = list(states())
ix = {s:i for i,s in enumerate(S)}
small = [i for i,s in enumerate(S) if max(s)<4]
assert (len(S),len(small))==(87,74)
perms = list(permutations(range(3)))
trans = [[ix[canon(tuple(s[j+3] for j in p)+tuple(s[j] for j in p))]
          for s in S] for p in perms]

@lru_cache(None)
def flips(m):
    return tuple(sum(1<<t[i] for i in range(len(S)) if m>>i&1) for t in trans)

def part(r):
    n,j,z = r
    h = parents[n][j]
    old = sorted(set(h)-{z})
    q = {v:i for i,v in enumerate(old)}
    g = nx.Graph()
    g.add_nodes_from(range(n-1))
    g.add_edges_from((q[u],q[v]) for u,v in h.edges() if z not in (u,v))
    return g,[q[u] for u in sorted(h[z])]

def extended(r):
    g,p = part(r)
    m = len(g)
    e = list(range(m,m+3))
    g.add_edges_from(zip(p,e))
    return g,range(m),p+e

def fixed_cnf(g,real,k):
    def x(v,c):
        return 1+k*v+c
    cs = []
    for v in g:
        row = [x(v,c) for c in range(k)]
        cs.append(row)
        cs.extend([-a,-b] for a,b in combinations(row,2))
    for u,v in g.edges():
        cs.extend([-x(u,c),-x(v,c)] for c in range(k))
    bad = [s for s in product(range(k),repeat=3) if len(set(s))!=2]
    for v in real:
        a,b,c = g[v]
        cs.extend([-x(a,i),-x(b,j),-x(c,l)] for i,j,l in bad)
    return cs

def partition_cnf(g,real):
    # A Boolean variable for equality of each unordered pair. Transitivity
    # makes every model a genuine partition, with no bound on its block count.
    eq = {}
    for i,(a,b) in enumerate(combinations(sorted(g),2),1):
        eq[a,b] = eq[b,a] = i
    cs = []
    for a,b,c in combinations(sorted(g),3):
        x,y,z = eq[a,b],eq[a,c],eq[b,c]
        cs.extend(([-x,-y,z],[-x,-z,y],[-y,-z,x]))
    cs.extend([-eq[a,b]] for a,b in g.edges())
    for v in real:
        row = [eq[a,b] for a,b in combinations(g[v],2)]
        cs.append(row)
        cs.extend([-a,-b] for a,b in combinations(row,2))
    return eq,cs

def four_table(r):
    g,real,boundary = extended(r)
    with Glucose4(bootstrap_with=fixed_cnf(g,real,4)) as sol:
        return sum(1<<i for i in small
                   if sol.solve(assumptions=[1+4*v+c for v,c in zip(boundary,S[i])]))

def unlimited_table(r):
    g,real,boundary = extended(r)
    eq,cs = partition_cnf(g,real)
    pairs = [(a,b,eq[boundary[a],boundary[b]]) for a,b in combinations(range(6),2)]
    with Glucose4(bootstrap_with=cs) as sol:
        return sum(1<<i for i,s in enumerate(S)
                   if sol.solve(assumptions=[v if s[a]==s[b] else -v for a,b,v in pairs]))

roots = []
for n,count in [(4,1),(6,2),(8,5),(10,19),(12,85)]:
    if n>4:
        generate(n)
    assert len(parents[n])==count
    for j,h in enumerate(parents[n]):
        autos = list(nx.algorithms.isomorphism.GraphMatcher(h,h).isomorphisms_iter())
        used = set()
        for z in sorted(h):
            if z not in used:
                used.update(a[z] for a in autos)
                if nx.is_connected(h.subgraph(set(h)-{z})):
                    roots.append((n,j,z))
print("rooted connected deletions",sorted(Counter(n for n,_,_ in roots).items()),flush=True)
four = [four_table(r) for r in roots]
empty = []
hist = Counter()
for a,m in enumerate(four):
    for b in range(a,len(roots)):
        for t,f in enumerate(flips(four[b])):
            k = (m&f).bit_count()
            hist[k] += 1
            if k==0:
                empty.append((a,b,t))
assert sum(hist.values())==935766 and len(empty)==6732
participants = sorted({i for a,b,t in empty for i in (a,b)})
unlim = {i:unlimited_table(roots[i]) for i in participants}
assert all(four[i]&~unlim[i]==0 for i in participants)
print("four-table emptiness by parent order:",
      sorted(Counter(roots[i][0] for i,m in enumerate(four) if not m).items()))
print("participating rooted fragments",len(participants),
      "of which unrestricted-table-empty",sum(not m for m in unlim.values()))
classification = Counter()
survivors = []
for a,b,t in empty:
    k = (unlim[a]&flips(unlim[b])[t]).bit_count()
    classification[(bool(four[a] and four[b]),bool(unlim[a] and unlim[b]),k)] += 1
    if k:
        survivors.append((a,b,t))
print("four-empty joins by (both four tables nonempty, both unrestricted tables nonempty,"
      " number of unrestricted compatible states)",sorted(classification.items()),flush=True)
print("four-compatible joins",sum(hist.values())-hist[0],
      "unrestricted-colourable but four-impossible joins",len(survivors),
      "unrestricted-impossible joins",len(empty)-len(survivors),flush=True)

def assemble(a,b,t):
    g,p = part(roots[a])
    h,q = part(roots[b])
    m = len(g)
    g = nx.disjoint_union(g,h)
    g.add_edges_from((p[i],m+q[perms[t][i]]) for i in range(3))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    return g

def describe(i):
    n,j,z = roots[i]
    h = parents[n][j]
    return dict(order=n,edges=sorted(tuple(sorted(e)) for e in h.edges()),
                deleted=z,ports=sorted(h[z]))

if survivors:
    a,b,t = min(survivors,key=lambda x:(roots[x[0]][0]+roots[x[1]][0],x))
    g = assemble(a,b,t)
    folder = Path(tempfile.mkdtemp(prefix="three-port-witness-"))
    for k in range(4,len(g)+1):
        cs = fixed_cnf(g,g,k)
        with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
            if sol.solve():
                pos = set(sol.get_model())
                colouring = [next(c for c in range(k) if 1+k*v+c in pos) for v in range(len(g))]
                assert all(colouring[u]!=colouring[v] for u,v in g.edges())
                assert all(len({colouring[u] for u in g[v]})==2 for v in g)
                break
            proof = sol.get_proof()
            (folder/f"unsat-{k}.cnf").write_text(f"p cnf {k*len(g)} {len(cs)}\n"+
                "".join(" ".join(map(str,row))+" 0\n" for row in cs))
            (folder/f"unsat-{k}.drup").write_text("\n".join(proof)+"\n")
    else:
        raise AssertionError("unrestricted table predicted a colouring")
    order = []
    while len(order)<len(g):
        used = set(order)
        order.append(max(set(g)-used,key=lambda v:(len(set(g[v])&used),
            sum((set(g[w])-{v})<=used for w in g[v]),-v)))
    counts = [0]*(len(g)+1)
    col = {}
    def visit(d,used):
        counts[d] += 1
        if d==len(order):
            return
        v = order[d]
        for c in range(min(used+1,4)):
            if any(col.get(w)==c for w in g[v]):
                continue
            col[v]=c
            if all(not all(u in col for u in g[w]) or len({col[u] for u in g[w]})==2
                   for w in g[v]):
                visit(d+1,max(used,c+1))
            del col[v]
    visit(0,0)
    assert counts[-1]==0
    data = dict(A=describe(a),B=describe(b),matching=perms[t],minimum=k,
                edges=sorted(tuple(sorted(e)) for e in g.edges()),colouring=colouring,
                prefix_order=order,valid_four_prefix_counts=counts)
    (folder/"witness.json").write_text(json.dumps(data))
    print("COUNTEREXAMPLE",json.dumps(data),"proof directory",folder)
else:
    a,b,t = min((e for e in empty if four[e[0]] and four[e[1]]),
                key=lambda e:(roots[e[0]][0]+roots[e[1]][0],e))
    g = assemble(a,b,t)
    eq,cs = partition_cnf(g,g)
    with Glucose4(bootstrap_with=cs) as sol:
        assert not sol.solve()
    print("Smallest incompatible join with individually four-feasible fragments:",
          describe(a),describe(b),"matching",perms[t],
          "four table sizes",(four[a].bit_count(),four[b].bit_count()),
          "unrestricted table sizes",(unlim[a].bit_count(),unlim[b].bit_count()),
          "direct unrestricted partition CNF (variables,clauses,status):",
          len(eq)//2,len(cs),"UNSAT")
```
