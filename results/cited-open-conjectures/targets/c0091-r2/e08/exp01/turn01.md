```python
import os, shutil, tempfile, itertools, importlib.util
from pathlib import Path
import networkx as nx

cwd = Path.cwd()
print("Executables:", {s: shutil.which(s) for s in (
    "nauty-geng", "geng", "genreg", "snarkhunter", "nauty-labelg",
    "g++", "clang++")})
print("Modules:", {s: bool(importlib.util.find_spec(s)) for s in (
    "pynauty", "igraph", "pysat", "numba")})
data = []
for root, ds, fs in os.walk(cwd):
    ds[:] = [d for d in ds if not d.startswith(".") and
             d not in ("node_modules", "__pycache__", "site-packages")]
    for f in fs:
        if any(x in f.lower() for x in ("cub", "census", ".g6", "nauty", "genreg", "snark")):
            data.append(str((Path(root)/f).relative_to(cwd)))
print("Local census/tool files:", len(data), sorted(data)[:100])
work = Path(tempfile.mkdtemp(prefix="threeport-", dir=cwd))
print("Work directory:", work.name)

module = r'''
import itertools
from functools import lru_cache

def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)

def words(w=()):
    if len(w) == 6:
        yield w
        return
    for x in range(max(w, default=-1)+2):
        if len(w)%2 and x == w[-1]:
            continue
        yield from words(w+(x,))

ST = tuple(words())
IX = {s:i for i,s in enumerate(ST)}
FOUR = sum(1<<i for i,s in enumerate(ST) if max(s)<4)
PER = tuple(itertools.permutations(range(3)))

def trans(s, p, rev=False):
    return canon(tuple(s[2*j+(k^int(rev))] for j in p for k in (0,1)))

MAP = {(p,r): tuple(IX[trans(s,p,r)] for s in ST)
       for p in PER for r in (False,True)}

@lru_cache(None)
def transform(m, p, rev=False):
    out = 0
    while m:
        b = m & -m
        out |= 1 << MAP[p,rev][b.bit_length()-1]
        m ^= b
    return out

def orbitpair(a,b):
    return min((transform(a,p),transform(b,p)) for p in PER)

def brute(G,z):
    # Enumerate internal partitions, then append the three virtual neighbours.
    # A virtual neighbour may use any existing class or one new class.
    import networkx as nx
    ports = tuple(sorted(G[z]))
    H = G.copy()
    H.remove_node(z)
    assert nx.is_connected(H)
    order = []
    left = set(H)
    while left:
        u = max(left, key=lambda x:(sum(v in order for v in H[x]),
                                    H.degree(x),-x))
        order.append(u)
        left.remove(u)
    pos = {u:i for i,u in enumerate(order)}
    prev = [[pos[v] for v in H[u] if pos[v]<i] for i,u in enumerate(order)]
    check = [[] for _ in order]
    for v in H:
        if v not in ports:
            ns = tuple(pos[u] for u in H[v])
            check[max(ns)].append(ns)
    col = [-1]*len(H)
    pn = [(pos[u], *(pos[v] for v in H[u])) for u in ports]
    ans = [0,0]
    def ext(j,k,w):
        if j==3:
            bit = 1<<IX[canon(w)]
            ans[1] |= bit
            if k<=4:
                ans[0] |= bit
            return
        i,a,b = pn[j]
        for x in range(k+1):
            if x!=col[i] and len({col[a],col[b],x})==2:
                ext(j+1,max(k,x+1),w+(col[i],x))
    def rec(i,k):
        if i==len(col):
            ext(0,k,())
            return
        for x in range(k+1):
            if any(col[j]==x for j in prev[i]):
                continue
            col[i]=x
            if all(len({col[a],col[b],col[c]})==2 for a,b,c in check[i]):
                rec(i+1,max(k,x+1))
    rec(0,0)
    return tuple(ans)
'''
(work/"boundary.py").write_text(module)
import sys
sys.path.insert(0,str(work))
import boundary as b
print("Boundary partitions by class count:",
      {k:sum(max(s)+1==k for s in b.ST) for k in range(2,7)})
graphs = {
    "K4": nx.complete_graph(4), "K33": nx.complete_bipartite_graph(3,3),
    "prism": nx.circular_ladder_graph(3), "cube": nx.cubical_graph(),
    "Petersen": nx.petersen_graph()
}
rels = {}
for name,G in graphs.items():
    a,u = b.brute(G,0)
    assert a & ~u == 0 and a & ~b.FOUR == 0
    rels[name] = (a,u)
    print(name, "deleted 0; ordered ports", sorted(G[0]),
          "4/inf counts", a.bit_count(),u.bit_count(),
          "masks",hex(a),hex(u))
bad4 = badinf = 0
for s,t in itertools.combinations_with_replacement(rels,2):
    a,u = rels[s]
    c,v = rels[t]
    for p in b.PER:
        if not (a & b.transform(c,p,True)):
            bad4 += 1
            if not (u & b.transform(v,p,True)):
                badinf += 1
            else:
                print("UNRESTRICTED-ONLY",s,t,p)
print("Initial 90 direct joins: four-disjoint",bad4,"also unrestricted-disjoint",badinf)
```
