```python
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import json
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
out = Path(mkdtemp(prefix="pentagon22-", dir="."))
print("workspace", out.resolve(), flush=True)

def rooted(T, x, a, direction):
    n = len(T)
    label, parent = [-1]*n, [-1]*n
    label[x], parent[x] = 0, a
    queue, code = [x], bytearray()
    for v in queue:
        row = T[v]
        k, d = row.index(parent[v]), len(row)
        code.append(d)
        for j in range(d):
            u = row[(k + direction*j) % d]
            if label[u] == -1:
                label[u], parent[u] = len(queue), v
                queue.append(u)
            code.append(label[u])
    return bytes(code)

def canonical(T):
    deg = list(map(len, T))
    color = [(deg[v], tuple(sorted(deg[u] for u in row))) for v,row in enumerate(T)]
    counts = Counter(color)
    c = min(counts, key=lambda k: (counts[k], k))
    flags = [(v,u) for v,row in enumerate(T) if color[v] == c for u in row]
    counts = Counter(color[u] for v,u in flags)
    b = min(counts, key=lambda k: (counts[k], k))
    return min(rooted(T,v,u,s) for v,u in flags if color[u] == b for s in (1,-1))

def children(T, target):
    # Delete a minimum-degree vertex of a child, then triangulate its hole
    # by a fan. For degree 3, 4 or 5 some fan avoids all exterior chords:
    # at most d-3 noncrossing exterior chords have at most 2(d-3)<d ends.
    n = len(T)
    deg = list(map(len, T))
    for d in (3,4,5):
        if (d == 3 and n+1 == target) or min(deg) < d-1:
            continue
        need = {v for v in range(n) if deg[v] < d}
        if len(need) > 2:
            continue
        for w,row in enumerate(T):
            if len(row) < 2*d-4:
                continue
            for i in range(len(row)):
                r = row[i:] + row[:i]
                p, q = r[0], r[d-2]
                if need - {p,q} or (d == 3 and w != min(w,p,q)):
                    continue
                S = list(T)
                S[w] = (p,n) + r[d-2:]
                j = T[p].index(w)
                S[p] = T[p][:j] + (n,) + T[p][j:]
                j = T[q].index(w) + 1
                S[q] = T[q][:j] + (n,) + T[q][j:]
                for u in r[1:d-2]:
                    j = T[u].index(w)
                    S[u] = T[u][:j] + (n,) + T[u][j+1:]
                S.append((w,) + r[:d-1])
                # One subsequent insertion can reduce the number of
                # degree-three vertices by at most two.
                if sum(len(z)==3 for z in S) <= 2*(target-n-1):
                    yield tuple(S)

def dual(T):
    faces = sorted((v,u,row[(j+1)%len(row)])
                   for v,row in enumerate(T) for j,u in enumerate(row)
                   if v < min(u,row[(j+1)%len(row)]))
    edges = [[tuple(sorted((f[j],f[(j+1)%3]))) for j in range(3)] for f in faces]
    sides = defaultdict(list)
    for i,ee in enumerate(edges):
        for e in ee:
            sides[e].append(i)
    assert all(len(s)==2 for s in sides.values())
    return tuple(tuple(sides[e][0] ^ sides[e][1] ^ i for e in ee)
                 for i,ee in enumerate(edges))

def marks(R, squares_only):
    orbits = {}
    for x,row in enumerate(R):
        for a in row:
            b,c = (v for v in row if v != a)
            if squares_only and not ((set(R[a]) & (set(R[b]) | set(R[c]))) - {x}):
                continue
            key = min(rooted(R,x,a,1), rooted(R,x,a,-1))
            if key not in orbits:
                orbits[key] = [x,a,0]
            orbits[key][2] += 1
    return list(orbits.values())

K4 = ((1,2,3),(2,0,3),(0,1,3),(1,0,2))
level = [K4]
for n in range(5,14):
    unique = {}
    for T in level:
        for S in children(T,13):
            key = canonical(S)
            if key not in unique:
                unique[key] = S
    level = list(unique.values())
    minimum4 = [T for T in level if min(map(len,T)) >= 4]
    print("dual triangulation order", n, "retained", len(level),
          "minimum-degree-four-or-more", len(minimum4), flush=True)
    if n == 12:
        print("order-20 control: all oriented edge orbits",
              sum(len(marks(dual(T),False)) for T in minimum4), flush=True)

records = []
for T in level:
    R = dual(T)
    G = nx.Graph((v,u) for v,row in enumerate(R) for u in row)
    assert len(R)==22 and all(d==3 for _,d in G.degree())
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    marked = marks(R,True)
    records.append((R,marked))
path = out/"order22.json"
with path.open("x") as f:
    json.dump(records,f,separators=(",",":"))
print("order-22 census: graphs, eligible graphs, directed marks, marked orbits",
      len(records), sum(bool(m) for _,m in records),
      sum(k for _,m in records for x,a,k in m), sum(len(m) for _,m in records),
      "seconds", round(monotonic()-start,2), flush=True)

# Pilot the simultaneous LP using every independent set, with exact
# equality rows for marginals and a rational check on the returned atoms.
R, M = next((R,M) for R,M in records if M)
x,a,_ = M[0]
b,c = sorted(set(R[x])-{a})
V = sorted(set(range(22))-{x})
adj = [sum(1<<u for u in row) for row in R]
def independent(rem, selected=0):
    if not rem:
        yield selected
    else:
        bit = rem & -rem
        yield from independent(rem ^ bit, selected)
        yield from independent((rem ^ bit) & ~adj[bit.bit_length()-1], selected|bit)
sets = list(independent(sum(1<<v for v in V)))
bits = np.array(sets,dtype=np.int64)
pairs = [(1<<a)|(1<<b), (1<<a)|(1<<c), (1<<a)|(1<<b)|(1<<c)]
U = np.array([(bits & p)==p for p in pairs],dtype=np.int8)
E = np.array([np.ones(len(bits))]+[((bits>>v)&1) for v in V],dtype=np.int8)
res = linprog(np.zeros(len(bits)), A_eq=E, b_eq=[8]+[3]*len(V),
              A_ub=U, b_ub=[2,2,1], method="highs-ds")
print("pilot x,a,b,c", (x,a,b,c), "independent sets",len(sets),"LP status",res.status)
if res.success:
    atoms = [(sets[j],Fraction(float(res.x[j])).limit_denominator(10**7))
             for j in np.flatnonzero(res.x>0)]
    assert all(p>=0 and all(not (s>>v&1 and s&adj[v]) for v in V) for s,p in atoms)
    assert sum(p for s,p in atoms)==8
    assert all(sum(p for s,p in atoms if s>>v&1)==3 for v in V)
    h = [sum(p for s,p in atoms if s&k==k) for k in pairs]
    assert all(i<=j for i,j in zip(h,(2,2,1)))
    print("exact pilot overlaps", list(map(str,h)), "atoms (vertex bitmask, mass in eighths)",
          [(s,str(p)) for s,p in atoms])
```
