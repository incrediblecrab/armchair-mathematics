```python
from itertools import product, combinations
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

cells = [(0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),
         (2,6,7),(5,6,9),(5,9,10),(0,6,11)]
centers = [12,13,14,8,15,16,17,18]
path = {(i,i+1) for i in range(5)}
words = [w for w in product(range(4), repeat=6)
         if tuple(dict.fromkeys(w)) == tuple(range(len(set(w))))]
assert len(words) == 187
pc = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
shifts = np.arange(6, dtype=np.uint32)*4

def faces(a,b,guards):
    out = []
    for i,c in enumerate(cells):
        if len(c) == 4:
            mode = a if i == 0 else b
            if mode != 'C':
                j = int(mode)
                x,y,z,t = c[j:]+c[:j]
                out.extend([(x,y,z),(x,z,t)])
                continue
        elif i not in guards:
            out.append(c)
            continue
        out.extend((u,v,centers[i]) for u,v in zip(c,c[1:]+c[:1]))
    return out

def graph(F):
    G = nx.Graph()
    for f in F:
        G.add_edges_from(combinations(f,2))
    return G

def check_disk(F):
    G = graph(F)
    assert all(len(set(f)) == 3 for f in F)
    assert len(set(map(frozenset,F))) == len(F)
    inc = Counter(tuple(sorted(e)) for f in F for e in combinations(f,2))
    assert set(inc.values()) <= {1,2}
    rim = nx.Graph([e for e,n in inc.items() if n == 1])
    assert nx.is_connected(G) and nx.is_connected(rim)
    assert all(d == 2 for _,d in rim.degree())
    assert len(G)-len(inc)+len(F) == 1
    for v in G:
        link = nx.Graph([tuple(x for x in f if x != v) for f in F if v in f])
        deg = sorted(d for _,d in link.degree())
        assert nx.is_connected(link)
        assert deg == ([1,1]+[2]*(len(link)-2) if v in rim else [2]*len(link))
    return tuple(nx.cycle_basis(rim)[0])

def pareto(x):
    x = np.unique(x)
    keep = []
    while x.size:
        m = x[-1]  # Every strict superset is a larger packed integer.
        keep.append(m)
        x = x[(x & m) != x]
    return ((np.asarray(keep,np.uint32)[:,None] >> shifts) & 15).astype(np.uint8)

def profiles(F):
    G = graph(F)
    off = sorted(set(G)-set(range(6)))
    ids = np.arange(4**len(off), dtype=np.uint32)
    col = {v: (1 << ((ids >> (2*j)) & 3)).astype(np.uint8)
           for j,v in enumerate(off)}
    zero = np.zeros(len(ids),np.uint8)
    base = {v: reduce(or_,(col[u] for u in G[v] if u in col),zero) for v in G}
    pins = {v: tuple(u for u in G[v] if u < 6) for v in G}
    ok = np.ones(len(ids),bool)
    for v in off:
        if not pins[v]:
            ok &= pc[base[v]] >= min(3,len(G[v]))
    base = {v:x[ok] for v,x in base.items()}
    varying = [(pins[v],[pc[base[v] | m] >= min(3,len(G[v])) for m in range(16)])
               for v in off if pins[v]]
    packed = reduce(or_,(base[i].astype(np.uint32) << (4*i) for i in range(6)))
    out = {}
    for w in words:
        def fixed(p):
            return reduce(or_,(1 << w[u] for u in p),0)
        good = np.ones(len(packed),bool)
        for p,table in varying:
            good &= table[fixed(p)]
        if good.any():
            const = sum(fixed(pins[i]) << (4*i) for i in range(6))
            out[w] = pareto(packed[good] | np.uint32(const))
    return out

def reverse_profiles(P):
    out = {}
    for w in words:
        raw = w[::-1]
        perm = list(dict.fromkeys(raw))
        key = tuple(perm.index(c) for c in raw)
        if key in P:
            perm += sorted(set(range(4))-set(perm))
            lut = np.array([sum(1 << perm[c] for c in range(4) if m >> c & 1)
                            for m in range(16)],np.uint8)
            out[w] = lut[P[key][:,::-1]]
    return out

layouts = [(a,b,g) for a,b in product('C01',repeat=2)
           for g in [(1,3),(4,7),(5,6),()]]
F = [faces(*s) for s in layouts]
P, degree, chords = [], [], []
for k,f in enumerate(F):
    rim = check_disk(f)
    assert path <= {tuple(sorted(e)) for e in zip(rim,rim[1:]+rim[:1])}
    G = graph(f)
    p = profiles(f)
    P.extend((p,reverse_profiles(p)))
    degree.append(tuple(len(G[i]) for i in range(6)))
    chords.append({tuple(sorted((u,v))) for u,v in G.edges
                   if max(u,v)<6}-path)
    if k == 0:
        print("Recorded pocket: supported words, maximal vectors:",
              len(p),sum(map(len,p.values())),flush=True)
        assert len(p) == 102 and (0,1,0,2,1,2) not in p

@lru_cache(None)
def right_table(side,w,t):
    b = P[side][w].T
    masks = np.arange(16,dtype=np.uint8)[None,:,None]
    ok = pc[b[:,None,:] | masks] >= np.array(t)[:,None,None]
    return [[int.from_bytes(s.tobytes(),'little') for s in row]
            for row in np.packbits(ok,axis=2,bitorder='little')]

def joined(a,table):
    for x in a:
        bits = table[0][x[0]]
        for j in range(1,6):
            bits &= table[j][x[j]]
            if not bits:
                break
        if bits:
            return True
    return False

def glued(i,j,r):
    def rel(v):
        return (5-v if r else v) if v < 6 else v+32
    return F[i]+[tuple(map(rel,f)) for f in F[j]]

def independent_sat(f):
    G = graph(f)
    label = {v:i for i,v in enumerate(sorted(G))}
    def X(v,c):
        return 1+4*label[v]+c
    with Solver(name='g3') as s:
        for v in G:
            s.add_clause([X(v,c) for c in range(4)])
            for c,d in combinations(range(4),2):
                s.add_clause([-X(v,c),-X(v,d)])
            for forbidden in combinations(range(4),min(3,len(G[v]))-1):
                s.add_clause([X(u,c) for u in G[v] for c in range(4)
                              if c not in forbidden])
        if not s.solve():
            return None
        pos = set(s.get_model())
        z = {v:next(c for c in range(4) if X(v,c) in pos) for v in sorted(G)}
        assert all(len({z[u] for u in G[v]}) >= min(3,len(G[v])) for v in G)
        return z

stats = Counter()
best = conflict = None
left = [{w:m.tolist() for w,m in P[2*i].items()} for i in range(len(F))]
for i in range(len(F)):
    for j in range(i,len(F)):
        for r in (0,1):
            cj = {(5-v,5-u) for u,v in chords[j]} if r else chords[j]
            if chords[i] & cj:
                stats['excluded_duplicate_chord'] += 1
                continue
            dj = degree[j][::-1] if r else degree[j]
            t = tuple(min(3,degree[i][k]+dj[k]-(1 if k in (0,5) else 2))
                      for k in range(6))
            side = 2*j+r
            common = sorted(left[i].keys() & P[side].keys())
            survivors = []
            for w in common:
                a = left[i][w]
                table = right_table(side,w,t)
                if joined(a,table):
                    survivors.append(w)
                elif all(any(table[k][x[k]] for x in a) for k in range(6)):
                    stats['word_passes_separately_not_jointly'] += 1
                    if conflict is None:
                        A,B = P[2*i][w],P[side][w]
                        passed = set()
                        for x in A:
                            q = pc[B | x] >= np.array(t)
                            passed.update(map(int,q @ (1 << np.arange(6))))
                        maximal = sorted(m for m in passed
                                         if not any(n != m and m & n == m for n in passed))
                        conflict = (layouts[i],layouts[j],r,w,maximal)
            n = len(survivors)
            stats['admissible_gluings'] += 1
            stats['common_word_orbits'] += len(common)
            stats['surviving_word_orbits'] += n
            stats['empty_gluings'] += (n == 0)
            if best is None or n < best[0]:
                best = (n,i,j,r,len(common),survivors[:3])
            if not n:
                f = glued(i,j,r)
                outer = check_disk(f)
                assert independent_sat(f) is None
                print("COUNTEREXAMPLE:",layouts[i],layouts[j],r,
                      "outer",outer,"bounded triangles",f,
                      "independent unrestricted map count 0",flush=True)
                raise SystemExit

n,i,j,r,h,ws = best
f = glued(i,j,r)
outer = check_disk(f)
z = independent_sat(f)
assert z is not None
print("Layout key: C=center; 0/1=diagonal joining cyclic positions 0,2 / 1,3;",
      "guard indices zero-based in cells; r=1 reverses second path.")
print("Totals:",dict(stats))
print("Narrowest:",layouts[i],layouts[j],"r",r,"common",h,"joint",n,"sample words",ws)
print("Independent witness by vertex label:",z,"outer",outer,"bounded faces",len(f))
print("First separate-not-joint conflict (maximal pass sets as bitmasks, bit 0=vertex 0):",
      conflict)
```
