```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip, json, tempfile
import networkx as nx

# Retain a definition-level audit for each of the ten added-critical witnesses.
# For a deletable arc u->v, four internally disjoint replacement paths certify
# that after every allowed vertex deletion, any use of u->v can be bypassed.
cases = {
    'KHaKAD@CH_`o': [(0,13),(4,2),(7,1),(9,5),(11,16),(12,8),(14,3),(15,6),(17,10)],
    'KQUc?C`CIO_w': [(0,3),(2,7),(6,5),(8,16),(9,12),(10,11),(13,1),(14,4),(17,15)],
    'KJaGAC`CkO?p': [(1,3),(2,8),(5,17),(6,16),(7,12),(10,4),(13,11),(14,0),(15,9)],
    'KHAMECoCGO``': [(1,16),(4,6),(5,8),(7,14),(9,11),(10,2),(13,3),(15,12),(17,0)],
    'KGEKAD`c?oco': [(2,3),(5,15),(7,17),(8,0),(9,11),(12,6),(13,4),(14,10),(16,1)],
    'KHOKECocGW?p': [(0,12),(2,6),(4,1),(7,10),(8,5),(11,15),(13,16),(14,9),(17,3)],
    'KIeKB?`CGC_p': [(0,6),(1,13),(3,11),(5,16),(8,7),(12,10),(14,4),(15,2),(17,9)],
    'K`OkECoCGO_p': [(1,7),(2,5),(3,13),(6,4),(8,17),(12,0),(14,9),(15,11),(16,10)],
    'K@EMAD`K?Oo`': [(0,9),(1,5),(4,17),(6,3),(8,14),(12,10),(13,7),(15,11),(16,2)],
    'KJaKACbC?O_b': [(2,10),(3,14),(5,0),(7,1),(9,17),(11,8),(12,4),(15,6),(16,13)],
}
N = 18
ALL = (1 << N) - 1
deletions = [sum(1 << v for v in s) for k in range(4)
             for s in combinations(range(N), k)]
assert len(deletions) == 988

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def reach(rows, root, alive, parent=None):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        v = b.bit_length()-1
        new = rows[v] & alive & ~seen
        if parent is not None:
            for w in bits(new):
                parent[w] = v
        seen |= new
        todo |= new
    return seen

def audit(code, matching):
    G = nx.from_graph6_bytes(code.encode())
    E = sorted(tuple(sorted(e)) for e in G.edges())
    A = {(i,j) for i,e in enumerate(E) for j,f in enumerate(E)
         if i != j and not set(e).isdisjoint(f)}
    assert len(A) == 72 and not A.intersection(matching)
    assert len({v for e in matching for v in e}) == 18
    A.update(matching)
    D = nx.DiGraph()
    D.add_nodes_from(range(N))
    D.add_edges_from(sorted(A))
    out = [sum(1 << w for w in D.successors(v)) for v in range(N)]
    inc = [sum(1 << w for w in D.predecessors(v)) for v in range(N)]
    assert Counter((a.bit_count(),b.bit_count()) for a,b in zip(out,inc)) == {
        (4,5):9,(5,4):9}
    trees, critical, deletable = [], [], []
    for S in deletions:
        alive = ALL ^ S
        root = next(bits(alive))
        p,q = [-1]*N,[-1]*N
        assert reach(out,root,alive,p) == reach(inc,root,alive,q) == alive
        trees.append((S,root,p,q))
    for u,v in sorted(A):
        D.remove_edge(u,v)
        paths = list(nx.node_disjoint_paths(D,u,v,cutoff=4))
        if len(paths) == 4:
            interior = []
            for p in paths:
                assert p[0] == u and p[-1] == v and len(p) == len(set(p))
                assert all(xy in A and xy != (u,v) for xy in zip(p,p[1:]))
                interior.extend(p[1:-1])
            assert len(interior) == len(set(interior))
            deletable.append((u,v,paths))
        else:
            out[u] ^= 1 << v
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue
                U = reach(out,u,ALL ^ S)
                if not (U >> v & 1):
                    break
            else:
                raise AssertionError(("missing separator",code,u,v))
            out[u] |= 1 << v
            W = ALL ^ (S | U)
            assert [(x,y) for x in bits(U) for y in bits(out[x] & W)] == [(u,v)]
            critical.append((u,v,S,U))
        D.add_edge(u,v)
    assert len(critical)+len(deletable) == 81 and deletable
    assert set(matching) <= {(u,v) for u,v,_,_ in critical}
    print(code, "strong 988/988, critical added 9/9, critical base",
          len(critical)-9, "/72, deletable base",len(deletable),flush=True)
    return dict(graph6=code, edges=E, matching=matching, trees=trees,
                critical=critical, deletable=deletable)

records = [audit(code,M) for code,M in cases.items()]
best = min(records, key=lambda a: len(a["deletable"]))
for label,r in [("highest cut count",records[0]),("fewest deletable among ten witnesses",best)]:
    example = min(r["deletable"],key=lambda z: (sum(map(len,z[2])),z[0],z[1]))
    print(label, "graph6:",r["graph6"],"G edges:",r["edges"],
          "matching:",r["matching"],"deletable arc and four bypasses:",example,flush=True)
data = dict(
    indexing="Line vertices 0 through 17 index the listed G edges, in order.",
    trees="(deleted mask, root, outward parents, inward parents); -1 at root or deleted vertices.",
    critical="(tail, head, deleted mask S, tail-shore mask U); sole crossing to V minus (S union U).",
    deletable="(tail, head, four internally disjoint directed paths avoiding this arc).",
    witnesses=records)
blob = gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0)
with tempfile.NamedTemporaryFile(prefix="cubic12-k4-audits-",suffix=".json.gz",
                                 dir=".",delete=False) as f:
    f.write(blob)
    path = Path(f.name)
stored = path.read_bytes()
assert json.loads(gzip.decompress(stored)) == json.loads(json.dumps(data))
print("saved:",path.name,"bytes:",len(stored),"sha256:",sha256(stored).hexdigest())
```
