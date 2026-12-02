```python
from itertools import combinations, permutations
from collections import Counter
import base64, zlib
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Glucose4, Minisat22

# Local labels 0,...,7 denote u1,u2,u3,u4,v1,v2,v3,v4.
B = {(0,1),(1,2),(2,3),(4,6),(4,7),(5,7),(0,4),(1,5),(2,6),(3,7)}
a,b,c,d = 0,3,5,6
rev = (5,1,2,6,7,0,3,4)
assert {tuple(sorted((rev[x],rev[y]))) for x,y in B} == B
assert tuple(rev[x] for x in (a,b,c,d)) == (c,d,a,b)

def expand(G, selection):
    H = G.copy()
    for cyc in selection:
        k, offset = len(cyc), len(H)
        for i,w in enumerate(cyc):
            z = cyc[(i+1)%k]
            t, tnext = offset+8*i, offset+8*((i+1)%k)
            H.remove_edge(w,z)
            H.add_edges_from((t+x,t+y) for x,y in sorted(B))
            H.add_edges_from([(w,t+a),(z,t+c),(t+d,tnext+b)])
    assert len(H) == len(G)+8*sum(map(len,selection))
    assert nx.is_connected(H) and all(v == 3 for _,v in H.degree())
    return H

def unsat_certificate(E, cnf, proof):
    # Check each addition by unit propagation in a different engine, with
    # no search. Omit deletions both from the checker and the emitted proof.
    additions = [list(map(int,s.split())) for s in proof if not s.startswith("d")]
    if not additions or additions[-1] != [0]:
        additions.append([0])
    root_conflict = False
    with Minisat22(bootstrap_with=cnf) as check:
        for row in additions:
            assert row[-1] == 0
            clause = row[:-1]
            if not root_conflict:
                ok, _ = check.propagate(assumptions=[-x for x in clause])
                assert not ok, ("not independently RUP-verified", row)
                root_conflict = not check.add_clause(clause, no_return=False)
    def pack(text):
        return base64.b85encode(zlib.compress(text.encode(),9)).decode()
    dimacs = f"p cnf {6*len(E)} {len(cnf)}\n" + "".join(
        " ".join(map(str,row+[0]))+"\n" for row in cnf)
    rup = "".join(" ".join(map(str,row))+"\n" for row in additions)
    print("VERIFIED UNSAT edges", E, flush=True)
    print("DIMACS zlib/base85", pack(dimacs), flush=True)
    print("RUP zlib/base85", pack(rup), flush=True)

def solve(H, detail=False):
    E = sorted(tuple(sorted(e)) for e in H.edges())
    m = len(E)
    inc = [set() for _ in H]
    for i,(x,y) in enumerate(E):
        inc[x].add(i)
        inc[y].add(i)
    one = [(inc[x] | inc[y]) - {i} for i,(x,y) in enumerate(E)]
    cnf = []
    for i in range(m):
        vs = list(range(6*i+1,6*i+7))
        cnf.append(vs)
        cnf.extend([-u,-v] for u,v in combinations(vs,2))
        two = set().union(*(one[j] for j in one[i])) - one[i] - {i}
        for js, colors in [(one[i],range(6)),(two,range(2,6))]:
            for j in sorted(js):
                if i < j:
                    cnf.extend([-vs[h],-(6*j+h+1)] for h in colors)
    with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
        if not s.solve():
            unsat_certificate(E,cnf,s.get_proof())
            return False
        pos = set(s.get_model())
    assignment = []
    for i in range(m):
        choices = [h for h in range(6) if 6*i+h+1 in pos]
        assert len(choices) == 1
        assignment.append(choices[0])
    classes = [[e for e,h in zip(E,assignment) if h == j] for j in range(6)]
    for h,cls in enumerate(classes):
        endpoints = {x for e in cls for x in e}
        assert len(endpoints) == 2*len(cls)
        if h >= 2:
            assert H.subgraph(endpoints).number_of_edges() == len(cls)
    if detail:
        L = nx.line_graph(H)
        L = nx.relabel_nodes(L,{e:tuple(sorted(e)) for e in L})
        distances = dict(nx.all_pairs_shortest_path_length(L))
        minima = [min((distances[e][f] for e,f in combinations(cls,2)),
                      default=None) for cls in classes]
        print("PRISM n,m,variables,clauses",len(H),m,6*m,len(cnf),
              "class sizes",list(map(len,classes)),"minimum distances",minima)
        print("PRISM coloring in lexicographic edge order",
              "".join(map(str,assignment)),flush=True)
    return True

prism = nx.Graph()
prism.add_nodes_from(range(6))
prism.add_edges_from([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])
prism_sel = ((0,1,2),(3,4,5))
assert solve(expand(prism,prism_sel),detail=True)

# Enumerate connected cubic graphs by BFS discovery order. When processing
# vertex i, its new neighbors must receive the next consecutive labels.
def skeletons(n):
    A = [0]*n
    seen = set()

    def mark_all_bfs_codes(G):
        def visit(order,i):
            if i == n:
                label = {x:j for j,x in enumerate(order)}
                seen.add(tuple(sum(1<<label[y] for y in G[x]) for x in order))
                return
            fresh = set(G[order[i]]) - set(order)
            for p in permutations(fresh):
                visit(order+p,i+1)
        for root in G:
            visit((root,),0)

    def visit(i,k):
        if i == n:
            key = tuple(A)
            if key not in seen:
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from((x,y) for x in range(n) for y in range(x+1,n)
                                 if A[x] & (1<<y))
                mark_all_bfs_codes(G)
                assert key in seen
                yield G
            return
        if i == k:
            return
        r = 3-A[i].bit_count()
        old = [j for j in range(i+1,k) if A[j].bit_count()<3]
        for t in range(max(0,r-len(old)),min(r,n-k)+1):
            for subset in combinations(old,r-t):
                targets = subset+tuple(range(k,k+t))
                for j in targets:
                    A[i] |= 1<<j
                    A[j] |= 1<<i
                yield from visit(i+1,k+t)
                for j in targets:
                    A[i] ^= 1<<j
                    A[j] ^= 1<<i
    yield from visit(0,1)

def selections(G):
    cycles = {3:[],5:[],7:[]}
    def walk(p):
        if len(p) in cycles and p[0] in G[p[-1]] and p[1]<p[-1]:
            cycles[len(p)].append(p)
        if len(p)<7:
            for y in G[p[-1]]:
                if y>p[0] and y not in p:
                    walk(p+(y,))
    for x in G:
        walk((x,))
    pairs = {tuple(sorted((p,q))) for p,q in combinations(cycles[3],2)
             if set(p).isdisjoint(q)}
    return [pairs,{(p,) for p in cycles[5]},{(p,) for p in cycles[7]}]

def canonical_cycle(p):
    i = p.index(min(p))
    q = p[i:]+p[:i]
    return min(q,(q[0],)+q[:0:-1])

print("CENSUS type order: two disjoint triangles, one 5-cycle, one 7-cycle",
      flush=True)
totals = Counter()
for n,expected in [(4,1),(6,2),(8,5),(10,19),(12,85)]:
    counts = Counter()
    for G in skeletons(n):
        counts["bases"] += 1
        by_type = selections(G)
        if not any(by_type):
            continue
        autos = list(GraphMatcher(G,G).isomorphisms_iter())
        for typ,pool in enumerate(by_type):
            counts["raw",typ] += len(pool)
            while pool:
                sel = min(pool)
                orbit = {tuple(sorted(canonical_cycle(tuple(f[x] for x in p))
                                      for p in sel)) for f in autos}
                assert sel in orbit and orbit <= pool
                pool -= orbit
                counts["orbits",typ] += 1
                H = expand(G,sel)
                if solve(H):
                    counts["SAT",typ] += 1
                else:
                    print("UNSAT skeleton and selection",sorted(G.edges()),sel,
                          flush=True)
                    counts["UNSAT",typ] += 1
    assert counts["bases"] == expected
    totals.update(counts)
    print("n",n,"skeletons",counts["bases"],
          {key:[counts[key,t] for t in range(3)]
           for key in ("raw","orbits","SAT","UNSAT")},flush=True)
print("TOTAL skeletons",totals["bases"],
      {key:[totals[key,t] for t in range(3)]
       for key in ("raw","orbits","SAT","UNSAT")},flush=True)
```
