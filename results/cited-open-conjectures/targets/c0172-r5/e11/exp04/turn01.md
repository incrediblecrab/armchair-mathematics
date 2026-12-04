```python
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import base64, json, tempfile, zlib
import networkx as nx
from pysat.solvers import Glucose4

# Ports are cyclically 0,1,2,3. For the slit these are m0,hL,m1,hR.
def slit():
    m, e = (0, 2, 4), (5, 6, 7)
    faces = [e]  # The old outer triangle is now a bounded face.
    sector = ("065", "076", "017", "167", "126",
              "286", "258", "235", "345", "568")
    for i in range(3):
        j = (i + 1) % 3
        a = 8 + 4*i
        v = (1 if i == 0 else 3, m[i], e[i], a, e[j], m[j], a+1, a+2, a+3)
        faces.extend(tuple(v[int(x)] for x in f) for f in sector)
        faces.append((e[i], a, e[j]))
    return faces

def tile(length, marks):
    p = (0, 2) if length == 1 else (0, 4, 2)
    faces = []
    nxt = max(3, max(p)) + 1
    for j in range(length):
        for k, pole in enumerate((1, 3)):
            a, b, c = p[j], p[j+1], pole
            if marks & (1 << (2*j+k)):
                faces.extend(((a,b,nxt), (b,c,nxt), (c,a,nxt)))
                nxt += 1
            else:
                faces.append((a,b,c))
    return faces

def disk(faces):
    mult = Counter(tuple(sorted(ab)) for f in faces for ab in combinations(f, 2))
    assert set(mult.values()) <= {1, 2}
    assert {ab for ab, k in mult.items() if k == 1} == {(0,1),(1,2),(2,3),(0,3)}
    g = nx.Graph(list(mult))
    assert nx.check_planarity(g)[0] and len(g)-len(mult)+len(faces) == 1
    assert set(g) == set(range(len(g)))
    return [sorted(g[v]) for v in range(len(g))]

def canonical(t):
    return tuple(dict.fromkeys(t).index(c) for c in t) if False else tuple(
        list(dict.fromkeys(t)).index(c) for c in t)

traces = [t for t in product(range(4), repeat=4) if canonical(t) == t]
def table(faces):
    adj = disk(faces)
    n = len(adj)
    def x(v,c): return 1+4*v+c
    cnf = []
    for v in range(n):
        xs = [x(v,c) for c in range(4)]
        cnf.append(xs)
        cnf.extend([-a,-b] for a,b in combinations(xs,2))
    for v in range(4,n):
        ns = adj[v]
        k = min(len(ns),3)
        if len(ns) == k:
            cnf.extend([-x(a,c),-x(b,c)] for a,b in combinations(ns,2) for c in range(4))
        else:
            for S in combinations(range(4), 5-k):
                cnf.append([x(u,c) for u in ns for c in S])
    # Each output bit is equivalent to presence in the actual open neighborhood.
    bits = list(range(4*n+1, 4*n+17))
    for i,b in enumerate(bits):
        v,c = divmod(i,4)
        xs = [x(u,c) for u in adj[v]]
        cnf.append([-b]+xs)
        cnf.extend([b,-a] for a in xs)
    result = []
    for t in traces:
        rows = []
        with Glucose4(bootstrap_with=cnf) as s:
            for v,c in enumerate(t):
                s.add_clause([x(v,c)])
            def read():
                model = s.get_model()
                return sum(1<<i for i,b in enumerate(bits) if model[b-1] > 0)
            while s.solve():
                r = read()
                for i,b in enumerate(bits):
                    if not (r >> i) & 1:
                        required = [a for j,a in enumerate(bits) if (r >> j) & 1]
                        if s.solve(assumptions=required+[b]):
                            r = read()
                rows.append(r)
                # A subset of this joint row can never help a monotone demand.
                s.add_clause([b for i,b in enumerate(bits) if not (r >> i) & 1])
        result.append(sorted(rows))
    return result

f = slit()
adj = disk(f)
assert all(len(adj[8+4*i+k]) == 3 for i in range(3) for k in (0,2,3))
tables = {"S": table(f)}
for length in (1,2):
    for marks in range(1 << (2*length)):
        tables[f"{length}:{marks}"] = table(tile(length,marks))

srows = tables["S"]
assert all(not rows or t[1] != t[3] or t[0] == t[2]
           for t,rows in zip(traces,srows))
print("slit vertices, edges, bounded faces:", len(adj), sum(map(len,adj))//2, len(f))
print("slit canonical trace : number of maximal exact joint mask tuples")
print(" ".join("".join(map(str,t))+":"+str(len(r)) for t,r in zip(traces,srows)))
print("base diagonal tile counts (maximal rows summed over canonical traces):",
      {L:[sum(map(len,tables[f"{L}:{m}"])) for m in range(1<<(2*L))] for L in (1,2)})
data = zlib.compress(json.dumps({"traces":traces,"tables":tables},separators=(",",":")).encode(),9)
path = Path(tempfile.mkdtemp(prefix="slit-wheel-"))/"tables.z"
path.write_bytes(data)
print("table artifact:", path, "bytes:", len(data))
print("portable slit table:",base64.b85encode(zlib.compress(json.dumps(srows,separators=(",",":")).encode(),9)).decode())
```
