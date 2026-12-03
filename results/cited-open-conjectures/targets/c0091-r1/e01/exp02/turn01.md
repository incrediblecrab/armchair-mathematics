```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from pathlib import Path
import tempfile
import json
import networkx as nx
from pysat.solvers import Glucose4

# Independent labelled census: remove a specified highest-degree vertex and
# count choices of its neighbours in each residual-degree class.
@lru_cache(None)
def labelled(ds):
    if not ds:
        return 1
    d, rest = ds[0], ds[1:]
    if d >= len(ds):
        return 0
    groups = sorted(Counter(rest).items())
    ans = 0
    for take in product(*(range(min(d, m) + 1) for _, m in groups)):
        if sum(take) != d:
            continue
        new, ways = [], 1
        for (r, m), t in zip(groups, take):
            new.extend([r] * (m-t))
            if r > 1:
                new.extend([r-1] * t)
            ways *= comb(m, t)
        ans += ways * labelled(tuple(sorted(new, reverse=True)))
    return ans

@lru_cache(None)
def connected_mass(n):
    return labelled((3,) * n) - sum(
        comb(n-1, k-1) * connected_mass(k) * labelled((3,) * (n-k))
        for k in range(2, n, 2)
    )

parents = {4: [nx.complete_graph(4)]}

def generate(n):
    buckets = defaultdict(list)
    result = []
    def add(g):
        # Only a prefilter; deduplication within buckets is exact.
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
                base = nx.compose(h, nx.relabel_nodes(j, {v:k+v for v in j}))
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

def canonical(s):
    names = {}
    return tuple(names.setdefault(a, len(names)) for a in s)

S = sorted({canonical(s) for s in product(range(4), repeat=6)
            if all(s[i] != s[3+i] for i in range(3))})
index = {s:i for i,s in enumerate(S)}
perms = list(permutations(range(3)))
trans = [[index[canonical(tuple(s[3+j] for j in p) + tuple(s[j] for j in p))]
          for s in S] for p in perms]

@lru_cache(None)
def flipped(mask):
    return tuple(sum(1 << t[j] for j in range(len(S)) if mask >> j & 1)
                 for t in trans)

def clauses(g, real, k):
    # g has contiguous vertex IDs; only real vertices have neighbourhood constraints.
    def lit(v,c):
        return 1+k*v+c
    cs = []
    for v in g:
        row = [lit(v,c) for c in range(k)]
        cs.append(row)
        cs.extend([-a,-b] for a,b in combinations(row,2))
    for u,v in g.edges():
        cs.extend([-lit(u,c),-lit(v,c)] for c in range(k))
    bad = [(a,b,c) for a,b,c in product(range(k),repeat=3) if len({a,b,c}) != 2]
    for v in real:
        u,w,x = g[v]
        cs.extend([-lit(u,a),-lit(w,b),-lit(x,c)] for a,b,c in bad)
    return cs

def remaining(h,z):
    return [v for v in sorted(h) if v != z]

def table(h,z):
    old = remaining(h,z)
    q = {v:i for i,v in enumerate(old)}
    f = nx.relabel_nodes(h.subgraph(old), q, copy=True)
    ports = [q[v] for v in sorted(h[z])]
    ghosts = list(range(len(f),len(f)+3))
    f.add_edges_from(zip(ports,ghosts))
    with Glucose4(bootstrap_with=clauses(f,range(len(old)),4)) as solver:
        return sum(1 << i for i,s in enumerate(S)
                   if solver.solve(assumptions=[1+4*v+c for v,c in zip(ports+ghosts,s)]))

def assemble(A,B,p):
    def part(R,offset):
        n,j,z,_ = R
        h = parents[n][j]
        old = remaining(h,z)
        q = {v:offset+i for i,v in enumerate(old)}
        return nx.relabel_nodes(h.subgraph(old),q,copy=True), [q[v] for v in sorted(h[z])]
    a,pa = part(A,0)
    b,pb = part(B,len(a))
    g = nx.compose(a,b)
    g.add_edges_from((pa[i],pb[p[i]]) for i in range(3))
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    return g

def direct(g,k):
    with Glucose4(bootstrap_with=clauses(g,g,k)) as sol:
        if not sol.solve():
            return None
        pos = set(x for x in sol.get_model() if x > 0)
    c = [next(i for i in range(k) if 1+k*v+i in pos) for v in range(len(g))]
    assert all(c[u]!=c[v] for u,v in g.edges())
    assert all(len({c[u] for u in g[v]}) == 2 for v in g)
    return c

def describe(R):
    n,j,z,m = R
    h = parents[n][j]
    return dict(order=n, edges=sorted(tuple(sorted(e)) for e in h.edges()),
                deleted=z, ports=sorted(h[z]), states=m.bit_count())

def save_candidate(A,B,p,g,c):
    cs = clauses(g,g,4)
    with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
        assert not sol.solve()
        proof = sol.get_proof()
    # Independent exhaustive prefix counts, modulo first-occurrence colour renaming.
    order = []
    while len(order)<len(g):
        chosen = set(order)
        def priority(v):
            return (len(set(g[v]) & chosen),
                    sum((set(g[w])-{v}) <= chosen for w in g[v]), -v)
        order.append(max(set(g)-chosen,key=priority))
    counts = [0]*(len(g)+1)
    col = {}
    def rec(d,used):
        counts[d] += 1
        if d == len(g):
            return
        v = order[d]
        for a in range(min(used+1,4)):
            if any(col.get(w)==a for w in g[v]):
                continue
            col[v]=a
            if all(not all(u in col for u in g[w]) or len({col[u] for u in g[w]})==2
                   for w in g[v]):
                rec(d+1,max(used,a+1))
            del col[v]
    rec(0,0)
    assert counts[-1]==0
    data = dict(A=describe(A),B=describe(B),matching=p,
                glued_edges=sorted(tuple(sorted(e)) for e in g.edges()),
                colouring=c,prefix_order=order,valid_prefix_counts=counts)
    folder=Path(tempfile.mkdtemp(prefix="three-port-certificate-"))
    (folder/"witness.json").write_text(json.dumps(data))
    (folder/"four.cnf").write_text(f"p cnf {4*len(g)} {len(cs)}\n"+
                                   "".join(" ".join(map(str,row))+" 0\n" for row in cs))
    (folder/"four.drup").write_text("\n".join(proof)+"\n")
    print("COUNTEREXAMPLE",json.dumps(data), "saved",folder,"proof lines",len(proof),flush=True)

frags = []
def census(n):
    if n > 4:
        generate(n)
    mass = 0
    raw = 0
    oldlen = len(frags)
    for j,h in enumerate(parents[n]):
        assert set(h)==set(range(n)) and nx.is_connected(h) and all(d==3 for _,d in h.degree())
        autos = list(nx.algorithms.isomorphism.GraphMatcher(h,h).isomorphisms_iter())
        mass += factorial(n)//len(autos)
        used = set()
        for z in range(n):
            if z in used:
                continue
            orbit = {a[z] for a in autos}
            used.update(orbit)
            if nx.is_connected(h.subgraph(remaining(h,z))):
                raw += len(orbit)
                frags.append((n,j,z,table(h,z)))
    expected = connected_mass(n)
    print("CENSUS order,parents,generated_mass,exact_mass,connected_deletions,orbits:",
          n,len(parents[n]),mass,expected,raw,len(frags)-oldlen,flush=True)
    assert mass==expected, "incomplete parent census"

def compare():
    hist=Counter()
    empty=[]
    best=None
    for i,A in enumerate(frags):
        for j in range(i,len(frags)):
            B=frags[j]
            for t,f in enumerate(flipped(B[3])):
                k=(A[3]&f).bit_count()
                hist[k]+=1
                if best is None or k<best[0]:
                    best=(k,i,j,t)
                if k==0:
                    empty.append((i,j,t))
    k,i,j,t=best
    print("COMPARISONS",sum(hist.values()),"empty",len(empty),"smallest bins",sorted(hist.items())[:12],
          "min pair",describe(frags[i]),describe(frags[j]),perms[t],flush=True)
    for i,j,t in sorted(empty,key=lambda e: frags[e[0]][0]+frags[e[1]][0]):
        A,B,p=frags[i],frags[j],perms[t]
        g=assemble(A,B,p)
        c=direct(g,5)
        if c is not None:
            save_candidate(A,B,p,g,c)
            return True
    if empty:
        print("All",len(empty),"empty joins directly UNSAT also at five.",flush=True)
    return False

print("Canonical ordered four-colour states",len(S),flush=True)
for n in (4,6,8,10):
    census(n)
tri = frags[0]
bic = next(r for r in frags if r[0]==6 and nx.is_bipartite(parents[6][r[1]]))
control = assemble(tri,bic,perms[0])
print("K4/K33 control tables, intersections, direct k=3,k=4:",
      tri[3].bit_count(),bic[3].bit_count(),
      [(tri[3]&f).bit_count() for f in flipped(bic[3])],direct(control,3),direct(control,4),flush=True)
if not compare():
    census(12)
    compare()
```
