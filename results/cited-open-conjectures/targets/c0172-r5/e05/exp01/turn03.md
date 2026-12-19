```python
from pathlib import Path
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import json, tempfile
from pysat.solvers import Solver

raw = json.loads(Path("vh_raw_778nsbvd.json").read_text())
# The log does not define its five gap operations. Use an explicit convention:
# identify the adjacent terminals, or insert one V tile marked 0, 1, 2, or 3.
# Also keep the untriangulated quadrangle as an available tile.
gaps = ("", "V0", "V1", "V2", "V3")
satmask = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
join = tuple(tuple(satmask[x | y] for y in range(16)) for x in range(16))
bare = {a: tuple(len(v["N"][i]) == 2 for i in (2,3)) for a,v in raw.items()}

def reduce_rows(rows):
    # Within fixed terminal colors, a simultaneously larger four-mask tuple
    # dominates the smaller tuple for every prefix, suffix and closure test.
    groups = {}
    for l,r,x,y,p,q in rows:
        mask = satmask[x] | (satmask[y]<<4) | (satmask[p]<<8) | (satmask[q]<<12)
        groups.setdefault((l,r),set()).add(mask)
    out = []
    for (l,r),ms in sorted(groups.items()):
        best = []
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            if not any((m & b) == m for b in best):
                best.append(m)
        out.extend((l,r,m&15,(m>>4)&15,(m>>8)&15,m>>12) for m in sorted(best))
    return tuple(out)

local = {(a,q):reduce_rows(v["rows"][q]) for a,v in raw.items() for q in (0,1)}

@lru_cache(maxsize=4096)
def append(A,B,bothbare):
    by_l = [[] for _ in range(4)]
    for l,r,x,y,p,q in B:
        by_l[l].append((r,x,y,p,q))
    rows = set()
    for l,s,x,y,p,q in A:
        for r,z,t,u,v in by_l[s]:
            if (y|z).bit_count() >= (2 if bothbare else 3):
                rows.add((l,r,x,t,join[p][u],join[q][v]))
    return reduce_rows(rows)

def transfer(word,q):
    assert len(word)>=3
    A = local[word[0],q]
    for a,b in zip(word,word[1:]):
        A = append(A,local[b,q],bare[a][1] and bare[b][0])
    t = 2 if bare[word[-1]][1] and bare[word[0]][0] else 3
    return any(l==r and (x|y).bit_count()>=t and p==qmask==15
               for l,r,x,y,p,qmask in A)

def graph(word):
    n = len(word)
    assert n>=3
    N = [set() for _ in range(2+n)]
    for i,a in enumerate(word):
        adj = raw[a]["N"]
        vs = [0,1,2+i,2+(i+1)%n]+list(range(len(N),len(N)+len(adj)-4))
        N.extend(set() for _ in adj[4:])
        for j,nn in enumerate(adj):
            N[vs[j]].update(vs[k] for k in nn)
    assert all(v not in nn and all(v in N[u] for u in nn) for v,nn in enumerate(N))
    return N

def solve(N,q):
    var = lambda v,c: 1+4*v+c
    with Solver(name="g3") as s:
        for v,nn in enumerate(N):
            s.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                s.add_clause([-var(v,a),-var(v,b)])
            for forbidden in combinations(range(4), min(len(nn),3)-1):
                s.add_clause([var(u,c) for u in nn for c in range(4) if c not in forbidden])
        if not s.solve(assumptions=[var(0,0),var(1,q)]):
            return False
        m = set(s.get_model())
        col = [next(c for c in range(4) if var(v,c) in m) for v in range(len(N))]
        assert all(len({col[u] for u in nn})>=min(len(nn),3) for nn in N)
        return True

# EXPERIMENT
import networkx as nx
def faces_from_embedding(emb):
    seen = set()
    return [emb.traverse_face(u,v,seen) for u in emb for v in emb[u] if (u,v) not in seen]

stats = Counter()
for gs in product(gaps,repeat=3):
    w = tuple(s for a,g in zip(("V33","H0","H0"),gs) for s in (a,g) if s)
    N = graph(w)
    # A prescribed near-triangulation embedding: keep PQ in the first H0;
    # the second H0 is then the quadrangular outer face. Inserting a face
    # vertex only subdivides a triangle. Confirm the associated edge count.
    assert sum(map(len,N)) == 2*(3*len(N)-7)
    G = nx.Graph({v:list(nn) for v,nn in enumerate(N)})
    planar,emb = nx.check_planarity(G)
    assert planar
    fs = faces_from_embedding(emb)
    assert sorted(map(len,fs)) == [3]*(len(fs)-1)+[4]
    T = tuple(transfer(w,q) for q in (0,1))
    S = tuple(solve(N,q) for q in (0,1))
    assert T==S and any(S), (w,T,S)
    stats[T] += 1
print("125 controls under explicit gap convention (equal,unequal):",dict(stats))
print("Single-tile maximum reduced row counts:",
      [max(len(local[a,q]) for a in raw) for q in (0,1)])
print("Distinct joint generators including endpoint degree flags:",
      len({(bare[a],local[a,0],local[a,1]) for a in raw}))
for a in ("gap","V0","V3","V33","H0","H00","H33"):
    print(a,bare[a],*[len(local[a,q]) for q in (0,1)])
source = Path("script.py").read_text()
with tempfile.NamedTemporaryFile(mode="w",dir=".",prefix="vh_transfer_",suffix=".py",delete=False) as f:
    f.write(source.split("# EXPERIMENT\n")[0])
    print("Transfer module:",Path(f.name).name)
```
