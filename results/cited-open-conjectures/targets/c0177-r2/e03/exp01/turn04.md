```python
import itertools as it
import math
import shutil
import subprocess
from collections import Counter
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

start = monotonic()
orders = (4, 6, 8, 10, 12, 14)
counts = dict(zip(orders, (1, 2, 5, 19, 85, 509)))
masses = dict(zip(orders, (1, 70, 19320, 11166120, 11543439600, 19491385914000)))
bases = {}
geng = shutil.which("geng") or shutil.which("nauty-geng")
match = nx.isomorphism.categorical_node_match("w", None)

def census(n):
    found, buckets, mass = [], {}, 0

    def admit(edges):
        nonlocal mass
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        assert all(d == 3 for _, d in g.degree())
        if not nx.is_connected(g):
            return
        a = nx.to_numpy_array(g, nodelist=range(n), dtype=np.int32)
        w, diag = a @ a, []
        for _ in range(3, 11):
            w = w @ a
            diag.append(w.diagonal().copy())
        tags = [r.tobytes() for r in np.stack(diag, axis=1)]
        bucket = buckets.setdefault(tuple(sorted(tags)), [])
        nx.set_node_attributes(g, dict(enumerate(tags)), "w")
        if any(nx.is_isomorphic(g, h, node_match=match) for h in bucket):
            return
        aut = sum(1 for _ in nx.isomorphism.GraphMatcher(g, g, node_match=match).isomorphisms_iter())
        bucket.append(g)
        found.append(tuple(sorted(tuple(sorted(e)) for e in g.edges())))
        mass += math.factorial(n) // aut

    if geng:
        for line in subprocess.check_output([geng, "-cq", "-d3", "-D3", str(n)]).splitlines():
            admit(nx.from_graph6_bytes(line).edges())
    else:
        if n == 4:
            admit(it.combinations(range(4), 2))
        u, v = n-2, n-1
        for e in bases.get(n-2, []):
            for i, j in it.combinations(range(len(e)), 2):
                (a,b), (c,d) = e[i], e[j]
                admit(e[:i]+e[i+1:j]+e[j+1:]+((a,u),(b,u),(c,v),(d,v),(u,v)))
        for e in bases.get(n-4, []):
            for i, (x,y) in enumerate(e):
                a,b,c,d = range(n-4,n)
                admit(e[:i]+e[i+1:]+((x,a),(a,b),(a,c),(b,c),(b,d),(c,d),(d,y)))
        for k in range(4,n,2):
            m = n-k-2
            if m < k:
                break
            for il,e in enumerate(bases[k]):
                for h in bases[m][il if k == m else 0:]:
                    h = tuple((a+k,b+k) for a,b in h)
                    for i,(a,b) in enumerate(e):
                        for j,(c,d) in enumerate(h):
                            admit(e[:i]+e[i+1:]+h[:j]+h[j+1:]+((a,u),(b,u),(c,v),(d,v),(u,v)))
        pos = 0
        while len(found) < counts[n] and pos < len(found):
            e, pos = found[pos], pos+1
            es = set(e)
            for i,j in it.combinations(range(len(e)),2):
                (a,b),(c,d) = e[i],e[j]
                if len({a,b,c,d}) != 4:
                    continue
                for x,y in ((c,d),(d,c)):
                    f,h = tuple(sorted((a,x))),tuple(sorted((b,y)))
                    if f not in es and h not in es:
                        admit(e[:i]+e[i+1:j]+e[j+1:]+(f,h))
    assert len(found) == counts[n] and mass == masses[n]
    return found

for n in orders:
    bases[n] = census(n)
rim = [(i,(i+1)%16) for i in range(16)] + [
    (0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)]
rows = ["13524","02345","01345","01425","01235","01234"]
pent = [(5*i+k,5*i+(k+1)%5) for i in range(6) for k in range(5)]
pent += [(5*i+k,5*int(j)+rows[int(j)].index(str(i)))
         for i,row in enumerate(rows) for k,j in enumerate(row) if i < int(j)]
bases[16], bases[30] = [rim], [pent]

s = (1,1,2,3)
flip = (1,0,2,3)
perms = list(it.permutations(range(3)))
pairs = list(it.combinations(range(3),2))
patterns = [t for t in it.product(range(4),repeat=3) if t <= tuple(flip[c] for c in t)]
symbols = [(c,a,b) for c in range(4) for a in range(3) for b in range(4)
           if (a == 0) == (c == 2) and (b == 0) == (c == 3)]
sid = {x:i for i,x in enumerate(symbols)}
q = len(symbols)
def code(t):
    return t[0]+q*t[1]+q*q*t[2]
triples = [(z%q,z//q%q,z//(q*q)) for z in range(q**3)]
permcode = [tuple(code(tuple(t[i] for i in p)) for p in perms) for t in triples]
fs = [sid[flip[c],a,b] for c,a,b in symbols]
flipcode = [code(tuple(fs[i] for i in t)) for t in triples]
colors = [tuple(symbols[i][0] for i in t) for t in triples]
double = [sum(1 << k for k,(i,j) in enumerate(pairs) if t[i] == t[j] == 3) for t in colors]
adjperm = [[sum(1 << k for k,(i,j) in enumerate(pairs)
                if mask & (1 << pairs.index(tuple(sorted((p[i],p[j]))))))
            for p in perms] for mask in range(8)]
fit = [[j for j,(d,u,v) in enumerate(symbols) if c != d and a+u >= 2 and b+v >= 3]
       for c,a,b in symbols]

def lit(v,c):
    return 4*v+c+1

def instance(g):
    vs = sorted(g)
    D = dict(nx.all_pairs_shortest_path_length(g))
    clauses = []
    for v in vs:
        clauses.append([lit(v,c) for c in range(4)])
        clauses.extend([-lit(v,c),-lit(v,d)] for c,d in it.combinations(range(4),2))
    for u,v in it.combinations(vs,2):
        clauses.extend([-lit(u,c),-lit(v,c)] for c in range(4) if D[u][v] <= s[c])
    return vs,D,clauses

def frontier(n, g, ports):
    vs,D,clauses = instance(g)
    adj = sum(1 << k for k,(i,j) in enumerate(pairs) if D[ports[i]][ports[j]] == 1)
    conflicts = {v:tuple(sum(1 << u for u in vs if u != v and D[v][u] <= r)
                         for r in s) for v in vs}
    # h[i,c,r] is equivalent to capped port distance >= r.
    h, balls, aux = {}, {}, 4*n
    for i,p in enumerate(ports):
        for c in (2,3):
            for r in range(1,s[c]+1):
                inside = [v for v in vs if D[p][v] < r]
                balls[i,c,r] = sum(1 << v for v in inside)
                if r == 1:
                    h[i,c,r] = -lit(p,c)
                else:
                    aux += 1
                    h[i,c,r] = aux
                    clauses.extend([-aux,-lit(v,c)] for v in inside)
                    clauses.append([aux]+[lit(v,c) for v in inside])

    def read(model,t):
        used = [0]*4
        for v in vs:
            c = next(c for c in range(4) if model[4*v+c] > 0)
            assert not (used[c] & conflicts[v][c])
            used[c] |= 1 << v
        assert all(used[c] & (1 << p) for p,c in zip(ports,t))
        return tuple(sum(not (used[c] & balls[i,c,r]) for r in range(1,s[c]+1))
                     for i in range(3) for c in (2,3))

    result = []
    with Minisat22(bootstrap_with=clauses) as solver:
        for t in patterns:
            ass = [lit(p,c) for p,c in zip(ports,t)]
            coords = [(i,c) for i in range(3) for c in (2,3)]
            top = tuple(min([s[c]]+[D[ports[i]][p] for p,d in zip(ports,t) if d == c])
                        for i,c in coords)
            opt = [h[i,c,r] for (i,c),r in zip(coords,top) if r >= 2]
            if solver.solve(assumptions=ass+opt):
                assert read(solver.get_model(),t) == top
                maximal = [top]
            else:
                maximal = []
                while solver.solve(assumptions=ass):
                    vec = read(solver.get_model(),t)
                    maximal = [w for w in maximal if not all(x <= y for x,y in zip(w,vec))]
                    maximal.append(vec)
                    # Exclude precisely the profiles dominated by this witness
                    # for this fixed ordered port-colour triple.
                    improve = [h[i,c,d+1] for (i,c),d,b in zip(coords,vec,top) if d < b]
                    solver.add_clause([-x for x in ass]+improve)
            result.extend(code(tuple(sid[t[i],w[2*i],w[2*i+1]] for i in range(3)))
                          for w in maximal)
    return adj,tuple(sorted(result))

records, labels, adjacencies = [], [], []
for n,graphs in bases.items():
    hist = Counter()
    for gi,edges in enumerate(graphs):
        base = nx.Graph()
        base.add_nodes_from(range(n))
        base.add_edges_from(edges)
        assert nx.is_connected(base) and all(d == 3 for _,d in base.degree())
        for root in range(n):
            ports = sorted(base[root])
            g = base.copy()
            g.remove_node(root)
            if not nx.is_connected(g):
                hist["disconnected"] += 1
                continue
            adj,rec = frontier(n,g,ports)
            adjacencies.append(adj)
            records.append(rec)
            labels.append((n,gi,root))
            hist["lobes"] += 1
            hist["maximal profiles up to colour swap"] += len(rec)
            hist["uncolourable lobes"] += not rec
    print(n, dict(hist), "elapsed", round(monotonic()-start,1), flush=True)

N = len(records)
universe = (1 << N)-1
total = 3*N*(N+1)
raw = [[0]*len(triples) for _ in range(8)]
for i,(a,rec) in enumerate(zip(adjacencies,records)):
    bit = 1 << i
    for z in rec:
        raw[a][z] |= bit
        raw[a][flipcode[z]] |= bit

def transform(cube):
    for step in (1,q,q*q):
        nxt = [0]*len(cube)
        for base in range(0,len(cube),q*step):
            for off in range(step):
                at = base+off
                vals = [cube[at+j*step] for j in range(q)]
                for i,js in enumerate(fit):
                    val = 0
                    for j in js:
                        val |= vals[j]
                    nxt[at+i*step] = val
        cube = nxt
    return cube

def coverage(mode):
    allowed = [[max(t) < 2, 3 not in t, t.count(3) <= 1, True][mode] for t in colors]
    # The right adjacency mask must avoid left double-3 pairs and vice versa.
    cubes = {}
    for al in (range(8) if mode == 3 else (0,)):
        table = [0]*len(triples)
        for dl in (sorted(set(double)) if mode == 3 else (0,)):
            cube = [0]*len(triples)
            for ar in range(8):
                if ar & dl:
                    continue
                rr = raw[ar]
                for z in range(len(cube)):
                    if allowed[z] and not (al & double[z]):
                        cube[z] |= rr[z]
            cube = transform(cube)
            for z in range(len(cube)):
                if double[z] == dl:
                    table[z] = cube[z]
        cubes[al] = table
    missed,example = 0,None
    for i,rec in enumerate(records):
        rec = [z for z in rec if allowed[z]]
        target = (universe >> i) << i
        for k in range(6):
            table = cubes[adjperm[adjacencies[i]][k] if mode == 3 else 0]
            ok = 0
            for z in rec:
                ok |= table[permcode[z][k]]
                if ok == universe:
                    break
            gap = target & ~ok
            missed += gap.bit_count()
            if gap and example is None:
                example = (i,(gap & -gap).bit_length()-1,k)
    return missed,example

def joined(i,j,k):
    blocks,ports = [],[]
    for idx in (i,j):
        n,gi,r = labels[idx]
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(bases[n][gi])
        p = sorted(g[r])
        g.remove_node(r)
        vs = sorted(g)
        off = sum(len(h) for h in blocks)
        lab = {v:off+t for t,v in enumerate(vs)}
        blocks.append(nx.relabel_nodes(g,lab))
        ports.append([lab[v] for v in p])
    g = nx.compose(*blocks)
    cross = [(ports[0][u],ports[1][v]) for v,u in enumerate(perms[k])]
    g.add_edges_from(cross)
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    return g,cross

print("Lobes, unordered pairs, matching choices:", N, total//6, total, flush=True)
last_gap = None
for mode,name in enumerate(("all ports independent-coloured","no 3-coloured ports",
                            "at most one 3-coloured port per side","unrestricted")):
    missed,ex = coverage(mode)
    print(name, "exactly colourable", total-missed, "impossible under restriction", missed,
          "elapsed", round(monotonic()-start,1), flush=True)
    if ex:
        last_gap = ex
    if not missed or mode == 3:
        break

if last_gap is not None:
    i,j,k = last_gap
    g,cross = joined(i,j,k)
    vs,D,clauses = instance(g)
    print("Example:",labels[i],labels[j],"cut",cross,"whole edges",
          sorted(tuple(sorted(e)) for e in g.edges()),flush=True)
    with Minisat22(bootstrap_with=clauses) as sol:
        feasible = sol.solve()
        assert feasible == (missed == 0)
        if feasible:
            model = sol.get_model()
            col = [next(c for c in range(4) if model[4*v+c] > 0) for v in vs]
            minima = [min((D[a][b] for a,b in it.combinations(vs,2) if col[a] == col[b] == c),
                          default=math.inf) for c in range(4)]
            assert all(x > y for x,y in zip(minima,s))
            print("Unrestricted whole-graph witness:", "".join(map(str,col)), "minima", minima)
        else:
            print("Unrestricted profile exhaustion and direct SAT both negative; retain this edge list.")
```
