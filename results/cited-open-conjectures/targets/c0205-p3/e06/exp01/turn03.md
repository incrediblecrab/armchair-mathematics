```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import networkx as nx
import numpy as np

# k=3, p=0. Enumerate the two diagonal blocks up to independent row
# and column permutations, then test simultaneous heavy-edge witnesses.
n, k, t = 13, 3, 11

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def subs(m):
    z = m
    while True:
        yield z
        if not z:
            break
        z = (z - 1) & m

def transpose(lines, width):
    return tuple(sum(1 << x for x, v in enumerate(lines) if v >> y & 1)
                 for y in range(width))

def unions(lines):
    u = np.zeros(1 << len(lines), dtype=np.int16)
    rep = np.zeros_like(u)
    for i, line in enumerate(lines):
        b = 1 << i
        u[b:2*b] = u[:b] | line
        rep[b:2*b] = rep[:b] | (u[:b] & line)
    return u, rep

def key(g, R):
    def rooted(x, p):
        return ("r" if x in R else "c") + "(" + "".join(sorted(
            rooted(y, x) for y in g[x] if y != p)) + ")"
    return min(rooted(x, None) for x in g)

@lru_cache(None)
def trees(size):
    result = []
    for g in ([nx.empty_graph(1)] if size == 1 else nx.nonisomorphic_trees(size)):
        clr = nx.bipartite.color(g)
        seen = set()
        for b in (0, 1):
            R = [v for v in g if clr[v] == b]
            C = [v for v in g if clr[v] != b]
            code = key(g, set(R))
            if code not in seen:
                seen.add(code)
                result.append((len(R), len(C), tuple(
                    sum(1 << j for j, v in enumerate(C) if g.has_edge(u, v))
                    for u in R)))
    return result

def parts(total, count, least=1):
    if count == 1:
        if total >= least:
            yield (total,)
        return
    for z in range(least, total // count + 1):
        for more in parts(total-z, count-1, z):
            yield (z,) + more

@lru_cache(None)
def forests(r, s, h):
    out = []
    for sizes in parts(r+s, r+s-h):
        for ix in product(*(range(len(trees(z))) for z in sizes)):
            if any(sizes[j] == sizes[j-1] and ix[j] < ix[j-1]
                   for j in range(1, len(ix))):
                continue
            components = [trees(z)[i] for z, i in zip(sizes, ix)]
            if sum(c[0] for c in components) != r:
                continue
            shift, rows = 0, []
            for _, width, lines in components:
                rows.extend(v << shift for v in lines)
                shift += width
            out.append(tuple(rows))
    return out

def qblocks(s, r, q):
    # The cut Q has matching number >=3; its two parts each have >2
    # vertices, so a cover of size <=2 would contradict connectivity.
    base = tuple(1 << x if x < k else 0 for x in range(s))
    if q == k:
        return [base]
    assert q == k+1
    reps = {}
    for x, y in product(range(s), range(r)):
        if base[x] >> y & 1:
            continue
        Q = list(base)
        Q[x] |= 1 << y
        g = nx.empty_graph(r+s)
        g.add_edges_from((i, s+j) for i, line in enumerate(Q) for j in bits(line))
        sig = tuple(sorted(key(g.subgraph(c), set(range(s)))
                           for c in nx.connected_components(g)))
        reps.setdefault(sig, tuple(Q))
    return list(reps.values())

def projections(Q, r, s):
    # A,B = selected slack rows,cols; I,J = selected tight rows,cols.
    # Record sizes i,j only after witnessing an actual zero Q[I,J].
    fQ = transpose(Q, r)
    u, _ = unions(Q)
    v, _ = unions(fQ)
    shapes = set()
    for I in range(1 << s):
        i = I.bit_count()
        bcap = min((s-4+Q[x].bit_count() for x in bits(I)), default=s)
        for J in subs(((1 << r)-1) ^ int(u[I])):
            j = J.bit_count()
            acap = min((r-4+fQ[y].bit_count() for y in bits(J)), default=r)
            for a in range(1, min(r, acap, t-i-j-1)+1):
                b = t-i-j-a
                if not 1 <= b <= min(s, bcap):
                    continue
                if a+i < 2+(a>1) or b+j < 2+(b>1):
                    continue
                # Removing the tail row from a witness leaves a nonempty
                # row set, whose expansion must cover all outside columns.
                # Apply the transpose of this fact for the head column.
                if a == 1 and (J | int(u[I])) != (1 << r)-1:
                    continue
                if b == 1 and (I | int(v[J])) != (1 << s)-1:
                    continue
                shapes.add((a,b,i,j))
    lines = [(A,B,i,j) for a,b,i,j in shapes
             for A in by_size[r,a] for B in by_size[s,b]]
    return np.array(lines, dtype=np.int16).reshape((-1,4)).T

by_size = {(s,b): [v for v in range(1 << s) if v.bit_count() == b]
           for s in range(4,10) for b in range(s+1)}
pc = np.array([v.bit_count() for v in range(512)], dtype=np.int16)
idx = np.array([v.bit_length()-1 for v in range(512)], dtype=np.int16)

def mincaps(caps):
    out = np.full(1 << len(caps), 30, dtype=np.int16)
    for i, c in enumerate(caps):
        z = 1 << i
        out[z:2*z] = np.minimum(out[:z], c)
    return out

def classify(F, s, d, q, P):
    r = len(F)
    f = transpose(F, s)
    h = d+q
    # For each heavy edge its witness uses |L|-1 zeros in its column
    # and |R|-1 zeros in its row. By Lemma 2.1 no zero is reused in
    # the same role. Isolated lines cannot supply any such zeros.
    def usable(lines, other):
        z = lines.count(0)
        return min((len(lines)-z)*(n-k-2),
                   len(lines)*(n-k-1)-d-z*other)
    if usable(F,s)+usable(f,r) < h*(t-2):
        return "isolated-line budget"
    U, repeat = unions(F)
    V, _ = unions(f)
    ar, ac = (1 << r)-1, (1 << s)-1
    Z = ac ^ U[1:]
    if np.any((Z != 0) & (pc[1:1+len(Z)] + pc[Z] >= t)):
        return "empty heavy rectangle"
    # Mixed-block zeros available in each slack row/column.
    jc = [r+line.bit_count()-5 for line in F]
    ic = [s+line.bit_count()-5 for line in f]
    if min(jc+ic) < 0:
        return "impossible degree"
    A,B,i,j = P
    hit = U[A] & B
    ok = ((pc[hit] == 1) & ((hit & repeat[A]) == 0) &
          (i <= mincaps(ic)[B]) & (j <= mincaps(jc)[A]))
    A,B,i,j,hit = (z[ok] for z in (A,B,i,j,hit))
    y = idx[hit]
    xb = np.array(f, dtype=np.int16)[y] & A
    L, W = A ^ xb, B ^ hit
    ok = (((i != 0) | (U[L] == (ac ^ B))) &
          ((j != 0) | (V[W] == (ar ^ A))))
    x, y, L, i, W, j = (z[ok].tolist() for z in (idx[xb],y,L,i,W,j))

    # Each edge option specifies the actual other slack rows L and slack
    # columns W, and the numbers i,j of tight rows and columns. Enforce
    # pairwise disjoint L at a common head, W at a common tail.
    opts = defaultdict(list)
    for a,b,ell,u,w,v in zip(x,y,L,i,W,j):
        opts[a,r+b].append((ell,u,w,v))
    if len(opts) != h:
        return "no sole rectangle"
    IX, JY = s*(s-4)+q, r*(r-4)+q
    if (sum(min(o[1] for o in os) for os in opts.values()) > IX or
        sum(min(o[3] for o in os) for os in opts.values()) > JY or
        sum(min(o[1]+o[3] for o in os) for os in opts.values()) > IX+JY):
        return "total mixed budget"

    adj = [[] for _ in range(r+s)]
    for a,b in opts:
        adj[a].append(b)
        adj[b].append(a)
    caps = jc+ic
    seen = set()

    def put(states, mask, cost):
        if cost < states.get(mask, 100):
            states[mask] = cost

    def star(v, parent):
        seen.add(v)
        states = {0:0}
        for child in adj[v]:
            if child == parent:
                continue
            possible = star(child, v)
            if not possible:
                return {}
            nxt = {}
            for m1, c1 in states.items():
                for m2, c2 in possible.items():
                    if not (m1 & m2) and c1+c2 <= caps[v]:
                        put(nxt, m1 | m2, c1+c2)
            if not nxt:
                return {}
            states = nxt
        if parent < 0:
            return states
        out = {}
        for ell,u,w,jj in opts[min(v,parent),max(v,parent)]:
            mine,c,his,ch = (w,jj,ell,u) if v<r else (ell,u,w,jj)
            if any(not (m & mine) and z+c <= caps[v] for m,z in states.items()):
                put(out, his, ch)
        return out

    for a in range(r+s):
        if a not in seen and not star(a,-1):
            return "incompatible star witnesses"
    return "needs completion"

for r in (7,8,9):
    s = 13-r
    for d in range(r,10):
        for q in range(3,13-d):
            h = d+q
            total_zeros = (r+s)*(n-k-1)-2*d
            # This skips a whole class, not just selected Q shapes.
            if h*(t-2) > total_zeros:
                print((r,s,d,q), "all prefixes pruned: need", h*(t-2),
                      "row/column zero uses, available", total_zeros, flush=True)
                continue
            Fs = forests(r,s,h)
            for Q in qblocks(s,r,q):
                P = projections(Q,r,s)
                counts = Counter()
                first = None
                for F in Fs:
                    why = classify(F,s,d,q,P)
                    counts[why] += 1
                    if why == "needs completion" and first is None:
                        first = F
                print((r,s,d,q), "Q =", Q, "forests =", len(Fs),
                      dict(counts), "first survivor =", first, flush=True)
```
