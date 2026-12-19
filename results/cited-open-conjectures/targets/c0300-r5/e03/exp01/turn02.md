```python
from collections import Counter
from itertools import combinations
from time import monotonic
from base64 import b64encode
import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()

def E(u, v):
    return (u, v) if u < v else (v, u)

def ring(L):
    g = nx.Graph()
    for i in range(L):
        g.add_edges_from([(i, (i+1)%L), (i, L+i), (L+i, L+(i+2)%L)])
    return g

def insert(g, t):
    h = g.copy()
    n = len(g)
    for j, (u, v) in enumerate(t):
        h.remove_edge(u, v)
        h.add_edges_from([(u,n+j), (v,n+j), (n+j,n+3)])
    return h

def placements(g):
    planar, emb = nx.check_planarity(g)
    assert planar and nx.node_connectivity(g) == 3
    faces, seen = set(), set()
    for u,v in emb.edges():
        if (u,v) not in seen:
            f = emb.traverse_face(u,v,seen)
            assert len(f) == len(set(f))
            fe = [E(f[i-1],f[i]) for i in range(len(f))]
            faces.update(tuple(sorted(t)) for t in combinations(fe,3))
    autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    out = []
    for t in sorted(faces):
        if t in faces:
            orbit = {tuple(sorted(E(a[u],a[v]) for u,v in t)) for a in autos}
            assert orbit <= faces
            faces -= orbit
            out.append((t,len(orbit)))
    assert not faces
    return out

def children(L):
    base = ring(L)
    out = []
    for t,_ in placements(base):
        g = insert(base,t)
        if not any(nx.is_isomorphic(g,h) for _,h in out):
            out.append((t,g))
    return out

def local_cap(g,t):
    # A retained edge between ends of two different crossed edges
    # supplies a pentagon containing the new center.
    for e,f in combinations(t,2):
        for u in e:
            for v in f:
                if g.has_edge(u,v) and E(u,v) not in t:
                    return 4
    return 5

def lit(v,c):
    return 8*v+c+1

class Search:
    def __init__(self,g,k):
        self.g, self.k = g,k
        self.s = s = Minisat22()
        self.edges = sorted(E(u,v) for u,v in g.edges())
        self.gate = {e:8*len(g)+1+j for j,e in enumerate(self.edges)}
        for v in g:
            for cs in combinations(range(8),6):
                s.add_clause([lit(v,c) for c in cs])
        for e,h in self.gate.items():
            u,v = e
            for c in range(8):
                s.add_clause([h,-lit(u,c),-lit(v,c)])
            # With center colors 0,...,k-1, the subdivider must find
            # three free colors in the tail among the two endpoints.
            if k == 5:
                for a in e:
                    for c in range(5,8):
                        s.add_clause([-h,-lit(a,c)])
            else:
                assert k == 4
                for c,d in combinations(range(4,8),2):
                    for a in e:
                        for b in e:
                            s.add_clause([-h,-lit(a,c),-lit(b,d)])

    def test(self,t):
        k,s = self.k,self.s
        ass = [h if e in t else -h for e,h in self.gate.items()]
        u,v = t[0]
        # Permute tail colors to fix the first terminal's three colors.
        ass += [-lit(a,c) for a in (u,v) for c in range(k,k+3)]
        # After thinning to three colors, u uses 3 of the first 5,
        # or 2--3 of the first 4. Permute the center colors separately.
        ass += [lit(u,0),lit(u,1),-lit(u,k-1)]
        if k == 5:
            ass += [lit(u,2),-lit(u,3)]
        s.conf_budget(3000)
        res = s.solve_limited(assumptions=ass)
        if res is not True:
            return ("unsat" if res is False else "budget"), None
        pos = set(y for y in s.get_model() if y > 0)
        masks = []
        for a in range(len(self.g)):
            cs = [c for c in range(8) if lit(a,c) in pos]
            masks.append(sum(1<<c for c in cs[:3]))
        for a,b in t:
            free = [c for c in range(k,8) if not ((masks[a]|masks[b]) >> c & 1)]
            masks.append(sum(1<<c for c in free[:3]))
        masks.append((1<<k)-1)
        h = insert(self.g,t)
        assert all(m.bit_count() == 3 for m in masks[:-1])
        assert all(not (masks[a] & masks[b]) for a,b in h.edges())
        assert all(d == 3 for _,d in h.degree()) and not any(nx.triangles(h).values())
        return "exact",masks

def encode(ids,n):
    if len(ids) <= 16:
        return ids
    bits = sum(1<<i for i in ids).to_bytes((n+7)//8,"little")
    return "bits-le-base64:"+b64encode(bits).decode()

for L in (8,12,16):
    ch = children(L)
    assert len(ch) == {8:6,12:8,16:10}[L]
    totals,weighted = Counter(),Counter()
    witness = None
    for j,(parent_t,g) in enumerate(ch):
        ts = placements(g)
        solvers = {k:Search(g,k) for k in (4,5)}
        hist,unresolved = Counter(),[]
        for i,(t,mult) in enumerate(ts):
            if monotonic()-start > 275:
                print("TIME STOP before",L,j,i,"partial parent histogram",dict(hist),
                      "unresolved",encode(unresolved,len(ts)),flush=True)
                raise SystemExit
            k = local_cap(g,t)
            status,masks = solvers[k].test(t)
            key = (k,status)
            hist[key] += 1
            totals[key] += 1
            weighted[key] += mult
            if status != "exact":
                unresolved.append(i)
            elif witness is None or k < witness[0]:
                witness = (k,parent_t,t,masks)
        for obj in solvers.values():
            obj.s.delete()
        print("parent",L,j,"orbits",len(ts),"hist (cap in eighths,status)",dict(hist),
              "unresolved indices",encode(unresolved,len(ts)),flush=True)
    print("L",L,"orbit counts",dict(totals),"labeled counts over distinct parents",
          dict(weighted),"smallest certified example (eighths,t1,t2,vertex masks)",witness,
          "elapsed",round(monotonic()-start,1),flush=True)
```
