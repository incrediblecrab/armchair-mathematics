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

# Regenerate in this run; do not assume artifacts survive between runs.
for n in orders:
    found, buckets, mass = [], {}, [0]

    def admit(edges):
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
        mass[0] += math.factorial(n) // aut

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
            for il, e in enumerate(bases[k]):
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
    assert len(found) == counts[n] and mass[0] == masses[n]
    bases[n] = found

rim = [(i,(i+1)%16) for i in range(16)] + [
    (0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)]
rows = ["13524","02345","01345","01425","01235","01234"]
pent = [(5*i+k,5*i+(k+1)%5) for i in range(6) for k in range(5)]
pent += [(5*i+k,5*int(j)+rows[int(j)].index(str(i)))
         for i,row in enumerate(rows) for k,j in enumerate(row) if i < int(j)]
bases[16], bases[30] = [rim], [pent]
print("Verified census; elapsed", round(monotonic()-start,1), flush=True)

s = (1,1,2,3)
flip = (1,0,2,3)
perms = list(it.permutations(range(3)))
patterns = [t for t in it.product(range(4),repeat=3)
            if t.count(3) <= 1 and t <= tuple(flip[c] for c in t)]
symbols = [(c,a,b) for c in range(4) for a in range(3) for b in range(4)
           if (a == 0) == (c == 2) and (b == 0) == (c == 3)]
sid = {x:i for i,x in enumerate(symbols)}
q = len(symbols)
def code(a,b,c):
    return a+q*b+q*q*c
triples = [(z%q,z//q%q,z//(q*q)) for z in range(q**3)]
permcode = [tuple(code(*(t[i] for i in p)) for p in perms) for t in triples]
fs = [sid[flip[c],a,b] for c,a,b in symbols]
flipcode = [code(*(fs[i] for i in t)) for t in triples]
low = [all(symbols[i][0] < 2 for i in t) for t in triples]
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

def coloring(model,vs,D):
    classes = [[],[],[],[]]
    col = {}
    for v in vs:
        active = [c for c in range(4) if model[4*v+c] == lit(v,c)]
        assert len(active) == 1
        c = col[v] = active[0]
        classes[c].append(v)
    assert all(D[x][y] > s[c] for c in range(4) for x,y in it.combinations(classes[c],2))
    return col, classes

records, labels = [], []
for n, graphs in bases.items():
    hist = Counter()
    for gi,edges in enumerate(graphs):
        base = nx.Graph()
        base.add_nodes_from(range(n))
        base.add_edges_from(edges)
        for root in range(n):
            ports = sorted(base[root])
            g = base.copy()
            g.remove_node(root)
            if not nx.is_connected(g):
                hist["disconnected"] += 1
                continue
            vs,D,clauses = instance(g)
            profiles = set()
            with Minisat22(bootstrap_with=clauses) as solver:
                for t in patterns:
                    if not solver.solve(assumptions=[lit(p,c) for p,c in zip(ports,t)]):
                        continue
                    col,classes = coloring(solver.get_model(),vs,D)
                    assert tuple(col[p] for p in ports) == t
                    profiles.add(code(*(sid[col[p],
                                            min([2]+[D[p][v] for v in classes[2]]),
                                            min([3]+[D[p][v] for v in classes[3]])]
                                        for p in ports)))
            records.append(tuple(sorted(profiles)))
            labels.append((n,gi,root))
            hist["lobes"] += 1
            hist["verified_profiles"] += len(profiles)
    print(n, dict(hist), "elapsed", round(monotonic()-start,1), flush=True)

# For each profile, a bitset of right lobes that realize it. A three-axis
# Boolean transform computes the exact compatible-right set for each left
# profile without materializing a matrix of hundreds of millions of joins.
N = len(records)
universe = (1 << N)-1
buf = [bytearray((N+7)//8) for _ in triples]
for j,rec in enumerate(records):
    for z in rec:
        buf[z][j//8] |= 1 << (j%8)
raw = [int.from_bytes(b,"little") for b in buf]
del buf
def count_fits(only_low):
    cube = [(raw[z] | raw[flipcode[z]]) if not only_low or low[z] else 0
            for z in range(q**3)]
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
    missed, examples = 0, []
    for i,rec in enumerate(records):
        if only_low:
            rec = [z for z in rec if low[z]]
        target = (universe >> i) << i
        for k in range(6):
            ok = 0
            for z in rec:
                ok |= cube[permcode[z][k]]
                if ok == universe:
                    break
            gap = target & ~ok
            missed += gap.bit_count()
            if gap and len(examples) < 10:
                j = (gap & -gap).bit_length()-1
                examples.append((labels[i],labels[j],perms[k]))
    return missed,examples

total = 3*N*(N+1)
print("connected rooted lobes, unordered pairs, matching choices:", N, total//6, total)
for only_low in (True,False):
    missed,examples = count_fits(only_low)
    print("only independent port colours" if only_low else "at most one 3-port per lobe",
          "certified", total-missed, "unresolved", missed, flush=True)
    if not only_low and missed:
        print("Unresolved examples (not negative certificates):",examples)

# A reproducible whole-graph check, independent of the bitset transform.
sets = list(it.combinations(range(5),2))
root = (0,1)
vs = [x for x in sets if x != root]
ports = [i for i,x in enumerate(vs) if not set(x).intersection(root)]
g = nx.Graph()
for off in (0,9):
    g.add_edges_from((off+i,off+j) for i,j in it.combinations(range(9),2)
                     if not set(vs[i]).intersection(vs[j]))
g.add_edges_from((p,9+r) for p,r in zip(ports,reversed(ports)))
vs,D,clauses = instance(g)
with Minisat22(bootstrap_with=clauses) as solver:
    assert solver.solve()
    col,classes = coloring(solver.get_model(),vs,D)
    print("Petersen minus 01, lexicographic vertices, reversed port matching:",
          "".join(str(col[i]) for i in vs[:9]), "".join(str(col[i]) for i in vs[9:]),
          "minimum distances", [min((D[a][b] for a,b in it.combinations(C,2)),default=None)
                                for C in classes])
```
