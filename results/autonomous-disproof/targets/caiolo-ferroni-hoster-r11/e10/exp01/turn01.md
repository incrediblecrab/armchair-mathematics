```python
from collections import defaultdict
from functools import cache
from itertools import permutations
from math import comb
from time import monotonic
import networkx as nx
import sympy as sp

start = monotonic()
atlas = nx.graph_atlas_g()
by_n = defaultdict(list)
for gid, G in enumerate(atlas):
    by_n[len(G)].append(gid)

@cache
def bits(s):
    return tuple(1 << i for i in range(s.bit_length()) if s >> i & 1)

@cache
def expand(bs):
    a = [0]
    for b in bs:
        a += [s | b for s in a]
    return tuple(a)

def edge(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)

# Every proper contraction of a rank-7 input has at most six vertices.
# Lookup returns both its atlas representative and the transport of its marks.
lookup = {}
for n in range(1, 7):
    table = {}
    for gid in by_n[n]:
        edges = tuple(atlas[gid].edges())
        for perm in permutations(range(n)):
            code = sum(edge(perm[i], perm[j]) for i, j in edges)
            if code not in table:
                inv = [0] * n
                for i, j in enumerate(perm):
                    inv[j] = 1 << i
                table[code] = (gid, tuple(inv))
    assert len(table) == 1 << comb(n, 2)
    lookup[n] = table

# Kronecker packing: m=2^64, x=m^10. Along a chain the total phase
# exponent is at most n-1. At m=1 the absolute chain expansion is bounded
# by 2^(n+1) n! (n+1)! via the maximal chains of the partition lattice.
W = 64
M = 1 << W
X = M**10
K = [(-1)**j * sum(X**i for i in range(j+1)) for j in range(10)]
H = {}

@cache
def child_coeff(n, gid, free):
    p = len(atlas[gid])
    forced = ((1 << p)-1) ^ free
    a = [H[gid][forced | s] for s in expand(bits(free))]
    # Multilinear coefficients in the remaining, optional mark indicators.
    step = 1
    while step < len(a):
        for j in range(0, len(a), 2*step):
            for i in range(j+step, j+2*step):
                a[i] -= a[i-step]
        step *= 2
    return tuple(-K[n-p]*c for c in a)

def solve(gid):
    G = atlas[gid]
    n = len(G)
    full = (1 << n)-1
    nbr = [sum(1 << j for j in G[i]) for i in range(n)]
    N = [0]*(full+1)
    iso = [0]*(full+1)
    conn = [False]*(full+1)
    parts = [[()]] + [[] for _ in range(full)]
    for s in range(1, full+1):
        v = s & -s
        N[s] = N[s^v] | nbr[v.bit_length()-1]
        iso[s] = sum(b for b in bits(s) if not nbr[b.bit_length()-1] & s)
        u = v
        while True:
            t = u | (N[u] & s)
            if u == t:
                break
            u = t
        conn[s] = u == s
        t = s
        while t:
            if t & v and conn[t]:
                parts[s].extend((t,)+tail for tail in parts[s^t])
            t = (t-1) & s

    # KH*=B. Start with B_n and subtract the unique top contribution.
    a = [(-X)**n-K[n]] + [0]*full
    for s in range(1, full+1):
        z = full ^ s
        required = iso[z]
        for blocks in parts[s]:
            p = len(blocks)
            if p == n:
                continue
            code = 0
            freepairs = []
            for j, b in enumerate(blocks):
                nb = N[b]
                for i in range(j):
                    if nb & blocks[i]:
                        code |= 1 << (j*(j-1)//2+i)
                if b & (b-1) == 0 and not nb & z:
                    freepairs.append((j, b))
            cg, inv = lookup[p][code]
            pairs = sorted((inv[j], b) for j, b in freepairs)
            free = sum(c for c, b in pairs)
            orig = expand(tuple(b for c, b in pairs))
            shift = W*(s.bit_count()-p)
            for u, c in zip(orig, child_coeff(n, cg, free)):
                a[required | u] += c << shift

    # Evaluate the marking polynomial on every Boolean marking.
    for i in range(n):
        b = 1 << i
        for s in range(full+1):
            if s & b:
                a[s] += a[s^b]
    return a, iso[full]

def digits(z, w):
    half = 1 << (w-1)
    mask = 2*half-1
    out = []
    while z:
        t = ((z+half) & mask)-half
        out.append(t)
        z = (z-t) >> w
    return tuple(out) or (0,)

def gamma(h, n):
    hs = digits(h, 10*W)
    assert len(hs) == n and hs == hs[::-1]
    g = []
    for j in range((n-1)//2+1):
        g.append(hs[j]-sum(comb(n-1-2*i, j-i)*v for i,v in enumerate(g)))
    return tuple(g)

def evaluate(cs, t):
    v = 0
    for c in reversed(cs):
        v = v*t+c
    return v

def reps(gid, required):
    G = atlas[gid]
    full = (1 << len(G))-1
    autos = [tuple(1 << f[i] for i in G)
             for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    seen = set()
    for a in range(full+1):
        if a & required != required or a in seen:
            continue
        ii = tuple(b.bit_length()-1 for b in bits(a))
        seen.update(sum(f[i] for i in ii) for f in autos)
        yield a

for n in range(1, 7):
    for gid in by_n[n]:
        h, req = solve(gid)
        H[gid] = tuple(v if a & req == req else 0 for a,v in enumerate(h))
    child_coeff.cache_clear()

# Repack the four gamma coefficients at m=2+t for exact symbolic
# discriminants. A 320-bit digit comfortably bounds each discriminant
# coefficient: even the crude absolute chain bound, times 3^7 for the
# parameter shift and 2^12 for gamma conversion, gives < 2^64 per input.
D = 320
T = 1 << D
t = sp.Symbol('t')
tested = defaultdict(int)
seen = {}
exceptional = []
minima = {}
examples = {}
for gid in by_n[7]:
    h, req = solve(gid)
    for a in reps(gid, req):
        kind = 'none' if a == 0 else 'all' if a == 127 else 'partial'
        tested[kind] += 1
        g = gamma(h[a], 7)
        if g not in seen:
            rows = tuple(digits(v, W) for v in g)
            assert all(len(row) <= 7 for row in rows)
            u,v,w,z = (evaluate(row, T+2) for row in rows)
            disc = v*v*w*w-4*u*w**3-4*v**3*z-27*u*u*z*z+18*u*v*w*z
            coeff = digits(disc, D)
            assert len(coeff) <= 25
            endpoints = [digits(u,D), digits(z,D)]
            for row in endpoints:
                assert row[0] > 0 and min(row) >= 0
            simple = coeff[0] > 0 and min(coeff) >= 0
            seen[g] = simple
            if not simple:
                P = sp.Poly.from_list(list(reversed(coeff)),t,domain=sp.ZZ)
                # Isolate all real boundary points. Test integers on either
                # side of every boundary, including the unbounded last cell.
                integers = {0}
                if not P.is_zero:
                    for (l,r),mult in P.intervals(eps=sp.Rational(1,4)):
                        for k in range(int(sp.floor(l))-1,int(sp.ceiling(r))+2):
                            if k >= 0:
                                integers.add(k)
                bad = [(k+2,int(P.eval(k))) for k in sorted(integers) if P.eval(k)<0]
                exceptional.append((gid,a,rows,bad))
                if bad:
                    print('CANDIDATE',gid, sorted(atlas[gid].edges()),a,rows,bad,flush=True)
            data = (evaluate(rows[0],2), evaluate(rows[-1],2), coeff[0])
            minima['all inputs'] = tuple(map(min, zip(minima.get('all inputs',data), data)))
        if kind not in examples or (kind == 'partial' and gid == by_n[7][-1] and a == 1):
            examples[kind] = (gid,sorted(atlas[gid].edges()),a,
                              tuple(evaluate(digits(v,W),2) for v in g))
print('rank 7 atlas graphs', len(by_n[7]), 'mark-orbit counts', dict(tested))
print('distinct symbolic gamma cubics',len(seen),'disc coefficient certificates',sum(seen.values()))
print('needed boundary isolation',len(exceptional),'negative integer hits',sum(bool(e[-1]) for e in exceptional))
print('componentwise minima at m=2 (g0,g3,disc)',minima)
print('examples (atlas id,edges,mark bitmask,gamma at m=2)',examples)
print('seconds',round(monotonic()-start,2))
```
