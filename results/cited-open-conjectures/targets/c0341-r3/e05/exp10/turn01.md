```python
import itertools as it
import json
import tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
def eid(u,v):
    return ix[tuple(sorted((u,v)))]
def boundary(c):
    return sum(1 << eid(u,v) for u,v in zip(c,c[1:]+c[:1]))
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

F = [list(c) for c in it.combinations(range(12),3)
     if all(G.has_edge(u,v) for u,v in it.combinations(c,2))]
assert len(F) == 20
B = [boundary(f) for f in F]
D = nx.Graph()
for i,j in it.combinations(range(20),2):
    if B[i]&B[j]:
        D.add_edge(i,j)
def seam(i,j):
    p = nx.shortest_path(D,i,j)
    return sum(B[u]&B[v] for u,v in zip(p,p[1:]))

short = set()
def dfs(p, cost):
    for v in G[p[-1]]:
        t = cost+L[eid(v,p[-1])]
        if t > 7:
            continue
        if v == p[0] and len(p)>=3 and t%2:
            assert t == 7
            short.add(boundary(p))
        elif v > p[0] and v not in p:
            dfs(p+[v],t)
for v in G:
    dfs([v],0)
short = sorted(short)
sf = [i for i in range(20) if B[i] in short]
print("7-cycles by core edge count:", sorted(Counter(m.bit_count() for m in short).items()))
print("7-faces (face ID, terminals):", [(i,F[i]) for i in sf])

def minimal_transversals(h):
    trans = [0]
    for c in sorted(h,key=int.bit_count):
        keep = {m for m in trans if m&c}
        new = {m|(1<<i) for m in trans if not m&c for i in bits(c)}
        # Adding one edge to an old minimal transversal is minimal iff
        # deleting any previously present edge destroys coverage of some constraint.
        for m in new:
            if all(not any((m ^ (1<<j)) == n for n in ()) for j in ()):
                pass
        keep.update(m for m in new if all(
            any(m & old == 1<<j for old in done+[c]) for j in bits(m)))
        trans = list(keep)
        done.append(c)
    return sorted(trans)

cases = []
for i,j in it.combinations(range(20),2):
    if not B[i]&B[j]:
        cases.append(([i,j],[seam(i,j)]))
for i,j,k in it.combinations(sf,3):
    if all(set(F[a]).isdisjoint(F[b]) for a,b in it.combinations((i,j,k),2)):
        cases.append(([i,j,k],[seam(i,k),seam(j,k)]))
profiles = {}
for faces,seams in cases:
    h = tuple(c for c in short if all((c&s).bit_count()%2==0 for s in seams))
    if h not in profiles:
        done = []
        profiles[h] = minimal_transversals(h)
    for bit,s in enumerate(seams):
        assert [i for i,b in enumerate(B) if (s&b).bit_count()%2] == sorted(
            [faces[bit],faces[-1]])
for n in (2,3):
    rows = []
    for faces,seams in cases:
        if len(faces)==n:
            h = tuple(c for c in short if all((c&s).bit_count()%2==0 for s in seams))
            rows.append((faces,profiles[h]))
    print("sheets",2**(n-1),"face choices",len(rows),
          "case/repair pairs",sum(len(r) for _,r in rows),
          "distinct repairs",len({m for _,r in rows for m in r}),
          "repair sizes",sorted(Counter(m.bit_count() for _,r in rows for m in r).items()))
    if rows:
        print("fewest repairs:", min((len(r),f) for f,r in rows),
              "most:",max((len(r),f) for f,r in rows))

out = Path(tempfile.mkdtemp(prefix="ico-branch-")) / "cases.json"
keys = {h:i for i,h in enumerate(profiles)}
out.write_text(json.dumps(dict(E=E,L=L,F=F,short=short,
    repairs=list(profiles.values()),cases=[
        [f,s,keys[tuple(c for c in short if all((c&x).bit_count()%2==0 for x in s))]]
        for f,s in cases])))
print("restart data:",out)
```
