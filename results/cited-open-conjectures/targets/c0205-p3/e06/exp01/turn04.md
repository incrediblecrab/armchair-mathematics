```python
from collections import Counter
from functools import lru_cache
from itertools import product
import networkx as nx
import numpy as np

# k=3, p=1. Keep the special matched slack-row/slack-column entry
# distinguished. It need not be critical: this tests both G=H and G=H+e.
n, k, t = 13, 3, 11
profiles = []
for r in range(7, 11):
    s = 14-r
    for d in range(max(r,s), 11):
        for q in range(2, 14-d-3):
            h = d+3+q
            supply = (r+s)*(n-k-1)-2*d
            demand = h*(t-2)
            print("r,s,d,q,h =", (r,s,d,q,h), "zero uses/supply =", (demand,supply))
            if demand <= supply:
                profiles.append((r,s,d,q,h))
assert profiles == [(7,7,7,2,12)]

# Both slack parts now have size 7 and all their lines have exactly
# 5 ones in G. The two tight parts have size 6; Q is a 2-matching.
# F0 is the 12-edge off-matching forest; F = F0 + the distinguished one.
# Every slack line has eight zeros. Across the 12 heavy-edge witnesses,
# 108 of the 112 zero uses are needed. An isolated F0 vertex wastes
# eight. An isolated K2 wastes 16-9=7 between its two endpoints.
pc = np.array([m.bit_count() for m in range(128)], dtype=np.int16)
index = np.array([m.bit_length()-1 for m in range(128)], dtype=np.int16)

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def trans(F):
    return tuple(sum(1 << x for x,v in enumerate(F) if v >> y & 1)
                 for y in range(7))

def unions(F):
    U = np.zeros(128, dtype=np.int16)
    rep = U.copy()
    for x,f in enumerate(F):
        b = 1 << x
        U[b:2*b] = U[:b] | f
        rep[b:2*b] = rep[:b] | (U[:b] & f)
    return U,rep

def limits(caps):
    a = np.full(128, 99, dtype=np.int16)
    for x,c in enumerate(caps):
        b = 1 << x
        a[b:2*b] = np.minimum(a[:b], c)
    return a

def ckey(g, R, x=-1, y=-1):
    def rec(v, p):
        label = ("R" if v == x else "r") if v in R else ("C" if v == y else "c")
        return label+"("+ "".join(sorted(rec(w,v) for w in g[v] if w != p))+")"
    return min(rec(v,None) for v in g)

@lru_cache(None)
def trees(size):
    out = []
    for g in ([nx.empty_graph(1)] if size == 1 else nx.nonisomorphic_trees(size)):
        col = nx.bipartite.color(g)
        seen = set()
        for b in (0,1):
            R = [v for v in g if col[v] == b]
            C = [v for v in g if col[v] != b]
            sig = ckey(g,set(R))
            if sig not in seen:
                seen.add(sig)
                out.append((len(R),len(C),tuple(sum(1 << j for j,v in enumerate(C)
                            if g.has_edge(u,v)) for u in R)))
    return out

def forests():
    for a in range(1,8):
        for ia,f in enumerate(trees(a)):
            for ib,g in enumerate(trees(14-a)):
                if f[0]+g[0] == 7 and (a != 7 or ia <= ib):
                    yield a, f[2] + tuple(z << f[1] for z in g[2])

# Project a heavy witness onto F as A x B, with I tight rows and J
# tight columns. Enumerate actual zero subrectangles of the fixed Q,
# retaining sizes only. X_i misses exactly 3+deg_Q(i) slack columns,
# and the transposed equality holds for Y_j.
shapes = set()
for I,J in product(range(64), repeat=2):
    if I & J & 3:
        continue
    i,j = I.bit_count(), J.bit_count()
    bmax = min((3+int(x<2) for x in bits(I)), default=7)
    amax = min((3+int(y<2) for y in bits(J)), default=7)
    for a in range(1,amax+1):
        b = t-a-i-j
        if not 1 <= b <= bmax:
            continue
        if a+i < 2+(a>1) or b+j < 2+(b>1):
            continue
        if a == 1 and (J | (I & 3)) != 63:
            continue
        if b == 1 and (I | (J & 3)) != 63:
            continue
        shapes.add((a,b,i,j))
by_size = [[v for v in range(1,128) if v.bit_count() == z] for z in range(8)]
P = np.array([(A,B,i,j) for a,b,i,j in sorted(shapes)
              for A in by_size[a] for B in by_size[b]], dtype=np.int16).T

def screen(F0, tag=None):
    F = list(F0)
    if tag is not None:
        x0,y0 = tag
        F[x0] |= 1 << y0
    f = trans(F)
    U,rep = unions(F)
    V,_ = unions(f)
    if tag is not None:
        Z = 127 ^ U[1:]
        if np.any((Z != 0) & (pc[1:] + pc[Z] >= t)):
            return "empty rectangle"
    # Exact for a known tag; relax the unplaced tag independently in
    # every line, so the first pass cannot discard a valid placement.
    extra = int(tag is None)
    jc = [1+v.bit_count()+extra for v in F]
    ic = [1+v.bit_count()+extra for v in f]
    A,B,i,j = P
    hit = U[A] & B
    ok = ((pc[hit] == 1) & ((rep[A] & hit) == 0) &
          (i <= limits(ic)[B]) & (j <= limits(jc)[A]))
    A,B,i,j,hit = (z[ok] for z in (A,B,i,j,hit))
    y = index[hit]
    xb = np.array(f, dtype=np.int16)[y] & A
    L,W = A ^ xb, B ^ hit
    # Without tight rows (columns), deleting the tail (head) must
    # cover all outside slack columns (rows) by expansion. One unplaced
    # tag can fix at most one missing outside line.
    ok = (((i != 0) | (pc[(127 ^ B) & ~U[L]] <= extra)) &
          ((j != 0) | (pc[(127 ^ A) & ~V[W]] <= extra)))
    if tag is not None:
        ok &= (xb != 1 << x0) | (y != y0)
    x,y,L,i,W,j = (z[ok].tolist() for z in (index[xb],y,L,i,W,j))
    opts = {}
    for a,b,ell,u,w,v in zip(x,y,L,i,W,j):
        opts.setdefault((a,7+b),[]).append((ell,u,w,v))
    if len(opts) != 12:
        return "missing sole-entry witness"
    # Each mixed block has 42-(24-2)=20 zeros.
    if (sum(min(o[1] for o in os) for os in opts.values()) > 20 or
        sum(min(o[3] for o in os) for os in opts.values()) > 20 or
        sum(min(o[1]+o[3] for o in os) for os in opts.values()) > 40):
        return "mixed zero budget"
    # Tree DP: actual other-slack masks must be disjoint at the
    # common endpoint, and tight-line counts must fit its mixed zeros.
    adj = [[] for _ in range(14)]
    for a,b in opts:
        adj[a].append(b)
        adj[b].append(a)
    caps = jc+ic
    seen = set()
    def insert(D,m,c):
        if c < D.get(m,99):
            D[m] = c
    def visit(v,p):
        seen.add(v)
        states = {0:0}
        for z in adj[v]:
            if z == p:
                continue
            child = visit(z,v)
            nxt = {}
            for m,u in states.items():
                for w,c in child.items():
                    if not (m & w) and u+c <= caps[v] and (m|w).bit_count()+u+c <= 8:
                        insert(nxt,m|w,u+c)
            states = nxt
            if not states:
                return {}
        if p < 0:
            return states
        out = {}
        for ell,u,w,j in opts[min(v,p), max(v,p)]:
            own,c,other,cost = (w,j,ell,u) if v<7 else (ell,u,w,j)
            if any(not (m & own) and z+c <= caps[v] and
                   (m|own).bit_count()+z+c <= 8 for m,z in states.items()):
                insert(out,other,cost)
        return out
    for v in range(14):
        if v not in seen and not visit(v,-1):
            return "incompatible stars"
    return "survives"

counts = Counter()
survivors = []
for a,F0 in forests():
    why = ("isolated vertex" if a==1 else "isolated edge" if a==2 else screen(F0))
    counts[why] += 1
    if why == "survives":
        survivors.append(F0)
print("unmarked forest prefixes:", dict(counts), "total", sum(counts.values()), flush=True)

marked = Counter()
left = []
for F0 in survivors:
    g = nx.empty_graph(14)
    g.add_edges_from((x,7+y) for x,v in enumerate(F0) for y in bits(v))
    cs = [g.subgraph(v) for v in nx.connected_components(g)]
    R = set(range(7))
    seen = set()
    for x,y in product(range(7),repeat=2):
        if F0[x] >> y & 1:
            continue
        sig = tuple(sorted(ckey(c,R,x,7+y) for c in cs))
        if sig in seen:
            continue
        seen.add(sig)
        why = screen(F0,(x,y))
        marked[why] += 1
        if why == "survives":
            left.append((F0,(x,y)))
print("inequivalent marked extensions of surviving prefixes:", dict(marked))
print("prefixes still requiring mixed-block completion:", len(left))
print("first remaining (F0 row masks, distinguished entry):", left[:10])
```
