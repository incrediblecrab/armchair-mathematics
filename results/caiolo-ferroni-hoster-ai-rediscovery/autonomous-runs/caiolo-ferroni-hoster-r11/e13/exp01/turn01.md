```python
from array import array
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial
import networkx as nx

R = 7
edges = [list(combinations(range(n), 2)) for n in range(R + 1)]
atlas = nx.graph_atlas_g()
size, mask, connected = {}, {}, {}
by_n = [[] for _ in edges]
for g, G in enumerate(atlas, 1):
    n = len(G)
    size[g] = n
    mask[g] = sum(1 << i for i, e in enumerate(edges[n]) if G.has_edge(*e))
    connected[g] = n > 0 and nx.is_connected(G)
    by_n[n].append(g)
empty = by_n[0][0]
assert len(by_n[7]) == 1044

# Canonical IDs for labeled graphs. A transposition and a cycle generate S_n.
ids = []
for n in range(R + 1):
    es = edges[n]
    table = array("H", [0]) * (1 << len(es))
    ep = {e: i for i, e in enumerate(es)}
    moves = []
    if n >= 2:
        for p in ([1, 0, *range(2, n)], [*range(1, n), 0]):
            bits = [1 << ep[tuple(sorted((p[i], p[j])))] for i, j in es]
            chunks = [[0] * 256 for _ in range(3)]
            for j in range(3):
                for v in range(1, 256):
                    i = 8*j + (v & -v).bit_length() - 1
                    chunks[j][v] = chunks[j][v & (v-1)] | (bits[i] if i < len(es) else 0)
            moves.append(chunks)
    for g in by_n[n]:
        todo = [mask[g]]
        assert table[todo[0]] == 0
        table[todo[0]] = g
        for v in todo:
            for a, b, c in moves:
                w = a[v & 255] | b[(v >> 8) & 255] | c[v >> 16]
                if not table[w]:
                    table[w] = g
                    todo.append(w)
    assert 0 not in table
    ids.append(table)

def partitions(s):
    if not s:
        yield ()
        return
    bit = s & -s
    for p in partitions(s ^ bit):
        yield (bit,) + p
        for i in range(len(p)):
            yield p[:i] + (p[i] | bit,) + p[i+1:]

ind, equal = {}, []
for n in range(R + 1):
    es = edges[n]
    ep = {e: i for i, e in enumerate(es)}
    sub = []
    for s in range(1 << n):
        v = [i for i in range(n) if (s >> i) & 1]
        sub.append([ep[e] for e in combinations(v, 2)])
    for g in by_n[n]:
        M = mask[g]
        ind[g] = [ids[s.bit_count()][sum(((M >> i) & 1) << j for j, i in enumerate(ix))]
                  for s, ix in enumerate(sub)]
    clique = [sum(1 << i for i in ix) for ix in sub]
    equal.append([(sum(clique[b] for b in p), len(p)) for p in partitions((1 << n)-1)])

# Exact Kronecker evaluation: t=m-2, x=t^(R+1). The digit base exceeds
# even 2^(4R) * ((R+1)!)^3 * Bell(R), a bound obtained by forgetting
# phases in each chain and bounding the l1 norms of falling factorials.
base = 1 << 144
m, x = base + 2, base**(R+1)
K = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(R+1)]
B = [(-x)**d for d in range(R+1)]
phase = [0, 1]
for k in range(2, R+1):
    phase.append(phase[-1] * (m-k+1))

# A positive type denotes the zero-set arrangement; a negative type
# denotes the graphic matroid of a connected compatible graph.
lower = {}
graphic_part = {empty: {(): 1}}
nonzero_part = {empty: {(): 1}}
block = {}

def partition_dist(g, first_block, rest_dist):
    S = (1 << size[g])-1
    sub = ind[g]
    out = defaultdict(int)
    # The first block contains vertex 0, so no partition is counted twice.
    for s in range(1, S+1, 2):
        for a, u in first_block(sub[s]).items():
            for b, v in rest_dist[sub[S^s]].items():
                out[tuple(sorted(a+b))] += u*v
    return dict(out)

def plain_block(g):
    if size[g] == 1:
        return {(): 1}
    return {(-g,): 1} if connected[g] else {}

@cache
def rank(q):
    return sum(size[abs(a)] - (a < 0) for a in q)

def proper_sums(q, dist):
    out = [0]*rank(q)
    for p, count in dist.items():
        if p != q:
            out[rank(p)] += count*V(p)
    return out

@cache
def V(q):
    if not q:
        return 1
    if len(q) == 1:
        dist = lower[q[0]]
    else:
        dist = {(): 1}
        for a in q:
            d = defaultdict(int)
            for p, u in dist.items():
                for b, v in lower[a].items():
                    d[tuple(sorted(p+b))] += u*v
            dist = d
    r = rank(q)
    return -sum(s*K[r-j] for j, s in enumerate(proper_sums(q, dist)))

def gamma(h):
    rows = []
    for i in range(R):
        row = []
        for j in range(R+1):
            h, v = divmod(h + base//2, base)
            row.append(v - base//2)
        assert row.pop() == 0
        rows.append(tuple(row))
    assert h == 0 and rows == rows[::-1]
    result = []
    for i in range(4):
        result.append(tuple(rows[i][k] - sum(comb(R-1-2*j, i-j)*p[k]
                                              for j, p in enumerate(result)) for k in range(R)))
    return tuple(result)

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[i+j] += u*v
    return c

def discriminant(G):
    a,b,c,d = G  # ascending y order
    bb, cc, ad, bc = mul(b,b), mul(c,c), mul(a,d), mul(b,c)
    terms = [mul(bb,cc), mul(mul(a,c),cc), mul(bb,mul(b,d)), mul(ad,ad), mul(ad,bc)]
    return tuple(u-4*v-4*w-27*z+18*h for u,v,w,z,h in zip(*terms))

def value(p,t):
    v = 0
    for a in reversed(p):
        v = v*t+a
    return v

def desc(g):
    return [e for i,e in enumerate(edges[size[g]]) if mask[g] >> i & 1]

gammas, exceptions = set(), []
degrees = Counter()
min_D0, min_nonzero, min_gamma0 = None, None, None
all_single_value = None
for n in range(1, R+1):
    for g in by_n[n]:
        gd = partition_dist(g, plain_block, graphic_part)
        graphic_part[g] = gd
        if n >= 2 and connected[g]:
            lower[-g] = gd
        if n == 1:
            block[g] = {(): 1}
        else:
            d = defaultdict(int)
            for eqmask, k in equal[n]:
                h = ids[n][mask[g] | eqmask]
                if connected[h]:
                    d[(-h,)] += phase[k]
            block[g] = dict(d)
    for g in by_n[n]:
        nd = partition_dist(g, block.__getitem__, nonzero_part)
        if n < R:
            nonzero_part[g] = nd
        d = defaultdict(int, nd)
        S = (1 << n)-1
        for z in range(1, S+1):
            a = ind[g][z]
            for p, w in nonzero_part[ind[g][S^z]].items():
                d[p+(a,)] += w
        if n < R:
            lower[g] = dict(d)
            continue
        sums = proper_sums((g,), d)
        H = sum(s*(B[n-j]-K[n-j]) for j,s in enumerate(sums))
        G = gamma(H)
        gammas.add(G)
        collapsed = tuple(value(p,-1) for p in G)
        if all_single_value is None:
            all_single_value = collapsed
        assert collapsed == all_single_value and collapsed[0] == factorial(R)
        if len(desc(g)) == len(edges[R]):
            assert G[0][0] == 135135
        D = discriminant(G)
        deg = max((i for i,v in enumerate(D) if v), default=-1)
        degrees[deg] += 1
        pos = min((v for v in D if v > 0), default=0)
        min_nonzero = pos if min_nonzero is None else min(min_nonzero,pos)
        cs = min(p[0] for p in G)
        min_gamma0 = cs if min_gamma0 is None else min(cs,min_gamma0)
        if min_D0 is None or D[0] < min_D0[0]:
            min_D0 = (D[0], desc(g), tuple(p[0] for p in G))
        if min(D) < 0 or D[0] <= 0 or min(v for p in G for v in p) < 0 or cs <= 0:
            exceptions.append((g,G,D))
        if not desc(g) or len(desc(g)) == 21:
            print("endpoint full edges:", len(desc(g)), "Gamma(m=2):", tuple(p[0] for p in G))
    print("finished vertex count", n, flush=True)

print("rank7 cases",len(by_n[7]),"distinct symbolic cubics",len(gammas))
print("discriminant degree histogram", sorted(degrees.items()))
print("minimum D(0), attaining full-edge graph, Gamma at m=2:", min_D0)
print("smallest positive D coefficient:",min_nonzero,"minimum Gamma coefficient at m=2:",min_gamma0)
print("coefficientwise certificate exceptions:",len(exceptions))
if exceptions:
    import sympy as sp
    t = sp.Symbol("t")
    failures = []
    for g,G,D in exceptions:
        p = sp.Poly.from_list(list(reversed(D)), t)
        cuts = {0}
        if not p.is_zero:
            for (a,b), mult in p.intervals(inf=0, eps=sp.Rational(1,4)):
                cuts.update(max(0,int(v)+k) for v in (a,b) for k in (-1,0,1,2))
        for j in sorted(cuts):
            if value(D,j) < 0:
                failures.append((desc(g),j+2,tuple(value(q,j) for q in G),value(D,j)))
                break
    print("integer discriminant failures:",len(failures),failures[:5])
```
