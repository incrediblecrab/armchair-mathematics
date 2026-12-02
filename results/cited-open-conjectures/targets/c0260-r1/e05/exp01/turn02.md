```python
from base64 import b64decode, b64encode
from collections import Counter, defaultdict
from itertools import combinations, permutations
from time import monotonic
import zlib
import networkx as nx
from pysat.solvers import Minisat22

data = "eNpNlFGPmzAMx9/5UoG6nEldBCc2caeeFHpwBxvdYNpDq2naZ5/tJLQvjX/Y/jt2ksK/JL98HflnGBOkz0PaJzgNBcnyUVhe5qEoeLl0Bf5ObPtUplDnmNgpoxdXP4sFVMCXX0atIzT6LbcF1GdvEdRWLUJYnyu12KtxJX+rq5ats2So8kfG1o6tGeaQwVbIWFVZrGseM675AV2dscoNLJLWveWWleXbnwxbtbhoQXkKtrq6hA4KDquxEyCAzo0teiCG4HGaE0E8D9A4wFSAgMo9Q9UzHAE5zHzTOsfqIaeFsjQCZ4YXAZF2Q0Kv8BDWAVnoiCoMkHdkoofDyHpPDnYvnk6AVMAaDTvCXe1dczAAPtQZDJ42tcH8yNQjaqPsYO2N9jOGvS2zE3iDTWD0RdF5aO7So2tnhTlNaOI6jqGRgUyG57aEMIYSllCUQcO8B7iFITcbcOXoQa3j1UBaADLeU1CWQttgAODx1j6MoXZR4OFMBZ5SMJV7F6As3+1925OeAoctATQneLz07DYoqrGPQFhjDNvHGTwe8AQnHqIZPfAxboPnt+FPwa0MfK1UQMMILey4U90O+R3o5Zsc8qwNLuM5QszpUyy3Tns/N/BQoPSTBbirfc85pDOtbmeWuUW1OQ5EZjBjddo8F71IG9C9n4t/C77TC++eIvw0wSNhS5DWK7ZQYze1FVBg1jvqocfGQ2G3Y1zj3gSuEc4KbxnEZ3YDnvWeb1UE/v+JHh2vP+2bCNxz6FXeaSbw14SwrvsP9RWI/Q=="
graphs = zlib.decompress(b64decode(data)).decode().splitlines()

# Mask bit k describes induced color 2+k on a non-stub edge.
states = [(c, m) for c in range(6) for m in range(16)
          if (1 <= m.bit_count() <= 2 if c < 2 else
              m.bit_count() <= 2 and not m & (1 << (c-2)))]
sid = {s: i for i, s in enumerate(states)}
assert len(states) == 48
actions = []
for p in permutations(range(2)):
    for q in permutations(range(4)):
        actions.append([sid[(p[c] if c < 2 else 2+q[c-2],
                             sum(1 << q[k] for k in range(4) if m >> k & 1))]
                        for c, m in states])
reps, orbits, oid = [], [], {}
for i in range(48):
    for j in range(48):
        if (i,j) not in oid:
            o = {(p[i],p[j]) for p in actions}
            for ij in o:
                oid[ij] = len(reps)
            reps.append((i,j))
            orbits.append(o)
rev = [oid[j,i] for i,j in reps]
def transpose(r):
    return sum(1 << rev[k] for k in range(len(reps)) if r >> k & 1)
def capacity(r):
    return sum(len(o) for k,o in enumerate(orbits) if r >> k & 1)

def edge(a,b):
    return (min(a,b), max(a,b))

def fragment(G,a,b):
    n = len(G)
    H = G.copy()
    H.remove_edge(a,b)
    H.add_edges_from(((a,n),(b,n+1)))
    es = sorted(edge(*e) for e in H.edges())
    idx = {e:i for i,e in enumerate(es)}
    L = nx.line_graph(H)
    def lit(i,c):
        return 6*i+c+1
    clauses = []
    for i in range(len(es)):
        vs = [lit(i,c) for c in range(6)]
        clauses.append(vs)
        clauses.extend([-x,-y] for x,y in combinations(vs,2))
    conflicts = []
    for e, ds in nx.all_pairs_shortest_path_length(L,cutoff=2):
        i = idx[edge(*e)]
        for f,d in ds.items():
            j = idx[edge(*f)]
            if i < j:
                conflicts.append((i,j,d))
                clauses.extend([-lit(i,c),-lit(j,c)]
                               for c in range(0 if d == 1 else 2,6))
    conditions, ports = [], []
    for side,(u,v) in enumerate(((a,n),(b,n+1))):
        s = idx[edge(u,v)]
        h,t = [idx[edge(u,w)] for w in H[u] if w != v]
        ports.append((s,h,t))
        aux = []
        for k in range(4):
            x = 6*len(es)+1+4*side+k
            y,z = lit(h,2+k),lit(t,2+k)
            clauses.extend(([-x,y,z],[x,-y],[x,-z]))
            aux.append(x)
        conditions.append([[lit(s,c)] + [x if m >> k & 1 else -x
                                         for k,x in enumerate(aux)] for c,m in states])
    r = 0
    with Minisat22(bootstrap_with=clauses) as solver:
        for k,(i,j) in enumerate(reps):
            if solver.solve(assumptions=conditions[0][i]+conditions[1][j]):
                model = solver.get_model()
                cols = [next(c for c in range(6) if model[lit(e,c)-1] > 0)
                        for e in range(len(es))]
                assert all(cols[h] != cols[t] or (d == 2 and cols[h] < 2)
                           for h,t,d in conflicts)
                actual = [(cols[s],sum(1 << (cols[e]-2) for e in (h,t) if cols[e]>=2))
                          for s,h,t in ports]
                assert actual == [states[i],states[j]]
                r |= 1 << k
    return r

print("states, ordered pair orbits, labeled pairs:",len(states),len(reps),sum(map(len,orbits)),flush=True)
start = monotonic()
generators = {}
multiplicity = Counter()
stats = defaultdict(list)
common = (1 << len(reps))-1
finished = 0
for g6 in graphs:
    G = nx.from_graph6_bytes(g6.encode())
    n = len(G)
    autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    remaining = {edge(*e) for e in G.edges()} - {edge(*e) for e in nx.bridges(G)}
    while remaining:
        a,b = min(remaining)
        remaining -= {edge(p[a],p[b]) for p in autos}
        reversible = any(p[a] == b and p[b] == a for p in autos)
        r = fragment(G,a,b)
        rt = transpose(r)
        assert not reversible or r == rt
        stats[n].append(capacity(r))
        orientations = [(r,a,b)] if reversible else [(r,a,b),(rt,b,a)]
        for mask,u,v in orientations:
            common &= mask
            multiplicity[mask] += 1
            candidate = (n,g6,u,v)
            if mask not in generators or candidate < generators[mask]:
                generators[mask] = candidate
    finished += 1
    if monotonic()-start > 255:
        break

print("completed graphs:",finished,"of",len(graphs),"last graph6:",graphs[finished-1])
for n, cs in sorted(stats.items()):
    print("order, unordered fragments, min/max labeled pairs:",n,len(cs),min(cs),max(cs))
print("oriented fragments, distinct oriented relations, common labeled pairs:",
      sum(multiplicity.values()),len(generators),capacity(common))
for k,(i,j) in enumerate(reps):
    c,m = states[i]
    d,h = states[j]
    if common >> k & 1 and c == d and not m & h:
        print("common repeatable compatible pair:",states[i],states[j])
        break
rows = ["%x %d %s %d %d %d" % (mask,*g,multiplicity[mask])
        for mask,g in sorted(generators.items())]
print("generator_rows_zlib_base64:",b64encode(zlib.compress("\n".join(rows).encode(),9)).decode())
print("elapsed seconds:",round(monotonic()-start,2))
```
