```python
import itertools as it
import math, os, pickle, tempfile
from collections import Counter, defaultdict
from functools import cache
import networkx as nx

def edge(u, v):
    return (u, v) if u < v else (v, u)

def seed(t):
    g = nx.cycle_graph(5)
    for a in (0, 2, 5, 8)[:t]:
        x, y = g[a]
        b = len(g)
        g.remove_node(a)
        nx.add_path(g, (a, b, b+1, b+2))
        g.add_edges_from(it.product((x,y), (a,b+2)))
    return g

def cycles(g):
    def visit(path):
        for v in g[path[-1]]:
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield tuple(path)
            if v > path[0] and v not in path:
                yield from visit(path+[v])
    for u in g:
        yield from visit([u])

def can_be_facial(g, f):
    # In a planar graph each C-bridge embeds in a disk. They can all
    # occupy the same side iff no two of their attachment sets conflict.
    idx = {v:i for i,v in enumerate(f)}
    rim = {edge(f[i-1],v) for i,v in enumerate(f)}
    att = [{idx[u],idx[v]} for u,v in g.edges
           if u in idx and v in idx and edge(u,v) not in rim]
    for comp in nx.connected_components(g.subgraph(set(g)-set(f))):
        att.append({idx[v] for u in comp for v in g[u] if v in idx})
    for a,b in it.combinations(att, 2):
        if len(a & b) >= 3:
            return False
        for x,y in it.combinations(sorted(a), 2):
            if any(x < z < y for z in b) and any(z < x or y < z for z in b):
                return False
    return True

def minimum_repairs(cs, t):
    pent = [frozenset(edge(f[i-1],v) for i,v in enumerate(f))
            for f in cs if len(f) == 5]
    @cache
    def solve(s):
        p = next((p for p in pent if p.isdisjoint(s)), None)
        if p is None:
            assert len(s) == t+1
            return {tuple(sorted(s))}
        if len(s) == t+1:
            return set()
        return set.union(*(solve(s | {e}) for e in p))
    out = sorted(solve(frozenset()))
    solve.cache_clear()
    return out

def maxsets(g):
    adj = [sum(1<<j for j in g[i]) for i in range(len(g))]
    @cache
    def alpha(s):
        if not s:
            return 0
        b = s & -s
        r = s ^ b
        return max(alpha(r), 1+alpha(r & ~adj[b.bit_length()-1]))
    def gen(s,m):
        if not s:
            yield m
            return
        b = s & -s
        r = s ^ b
        q = r & ~adj[b.bit_length()-1]
        if alpha(s) == alpha(r):
            yield from gen(r,m)
        if alpha(s) == 1+alpha(q):
            yield from gen(q,m|b)
    s = (1<<len(g))-1
    out = alpha(s), tuple(gen(s,0))
    alpha.cache_clear()
    return out

def face_tab(f, verts, allm):
    parts = {0:allm}
    for i,v in enumerate(f):
        p = {}
        for m,s in parts.items():
            pos = s & verts[v]
            neg = s ^ pos
            if pos:
                p[m | (1<<i)] = pos
            if neg:
                p[m] = neg
        parts = p
    return parts

@cache
def dihedral(d):
    return tuple(tuple((s+h*j)%d for j in range(d))
                 for h in (1,-1) for s in range(d))

@cache
def moves(d,m):
    return tuple(sum(((m>>v)&1)<<i for i,v in enumerate(perm))
                 for perm in dihedral(d))

blocks = []
univ = {}
for t in range(1,5):
    base = seed(t)
    cs = list(cycles(base))
    fs = [f for f in cs if can_be_facial(base,f)]
    length_counts = Counter()
    reps = minimum_repairs(cs,t)
    for F in reps:
        g = base.copy()
        added = {}
        for u,v in F:
            x = len(g)
            g.remove_edge(u,v)
            nx.add_path(g,(u,x,x+1,v))
            added[u,v], added[v,u] = (x,x+1), (x+1,x)
        def lift(f):
            return tuple(w for i,v in enumerate(f)
                         for w in (v,)+added.get((v,f[(i+1)%len(f)]),()))
        assert min(l for f in cs if (l:=len(lift(f)))%2) == 7
        fac = [lift(f) for f in fs]
        alpha, maxima = maxsets(g)
        assert 2*len(g)-5*alpha == -1
        verts = [sum(1<<i for i,m in enumerate(maxima) if m>>v&1)
                 for v in range(len(g))]
        allm = (1<<len(maxima))-1
        tabs = [face_tab(f,verts,allm) for f in fac]
        for f,tab in zip(fac,tabs):
            d = len(f)
            length_counts[d] += 1
            core = {m for m in tab if all(q in tab for q in moves(d,m))}
            if d in univ:
                univ[d].intersection_update(core)
            else:
                univ[d] = core
        blocks.append(dict(t=t,F=F,n=len(g),edges=tuple(sorted(edge(u,v) for u,v in g.edges)),
                           faces=fac,a=alpha,maxima=maxima,tabs=tabs))
    print("t, repairs, all seed cycles, exposable cycles, repaired facial-length histogram:",
          t,len(reps),len(cs),len(fs),dict(sorted(length_counts.items())),flush=True)
print("universal signatures at every exposable face and orientation:",
      {d:[tuple(i for i in range(d) if m>>i&1) for m in sorted(ms)]
       for d,ms in sorted(univ.items())},flush=True)

# Test whether arbitrary identifications on two shortest odd faces really
# yield more admissible pair interfaces than restrictions of full rotations.
d = 7
def even_arc(i,j):
    x = abs(i-j)
    return x if x%2 == 0 else d-x
for s in range(2,d+1):
    admissible = total = 0
    for A in it.combinations(range(d),s):
        iso = {tuple(p[i] for i in A) for p in dihedral(d)}
        for B in it.permutations(range(d),s):
            total += 1
            # Unequal even arc lengths produce an odd closed walk of length
            # 7 - |difference| using one arc from each block.
            good = all(even_arc(A[i],A[j]) == even_arc(B[i],B[j])
                       for i,j in it.combinations(range(s),2))
            assert good == (B in iso)
            admissible += good
    print("shared vertices, arbitrary injections, survive two-rim odd-walk filter:",
          s,total,admissible,flush=True)

# Strong sufficient invariant for arbitrary-depth trees: can each universal
# outgoing pattern extend to a single maximum with universal restrictions on
# ALL other exposable faces? Also measure the weaker one-child invariant.
globalstats = Counter()
localstats = Counter()
for b in blocks:
    fs, tabs = b["faces"],b["tabs"]
    allm = (1<<len(b["maxima"]))-1
    allow = [sum(tab.get(p,0) for p in univ[len(f)]) for f,tab in zip(fs,tabs)]
    every = allm
    for a in allow:
        every &= a
    for i,(f,tab) in enumerate(zip(fs,tabs)):
        for p in univ[len(f)]:
            globalstats[bool(tab[p] & every)] += 1
            for j in range(len(fs)):
                if i != j:
                    localstats[bool(tab[p] & allow[j])] += 1
print("universal output pattern extends universally to all faces / one other face:",
      dict(globalstats), dict(localstats),flush=True)

fd,path = tempfile.mkstemp(prefix="chain-glue-",suffix=".pickle")
with os.fdopen(fd,"wb") as out:
    pickle.dump((blocks,univ),out,protocol=5)
print("reusable computed tables:",path,os.path.getsize(path))
```
