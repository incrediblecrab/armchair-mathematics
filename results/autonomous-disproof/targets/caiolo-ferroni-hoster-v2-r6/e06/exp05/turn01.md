```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np
import sympy as sp

start = time.monotonic()
E = 18
masks = np.arange(1 << E, dtype=np.int32)
bits = [1 << j for j in range(E)]
pc = np.array([i.bit_count() for i in range(64)], dtype=np.int8)
u, v, w = [(masks >> k) & 63 for k in (0, 6, 12)]
links = ((u & v) != 0).astype(np.int8) + ((v & w) != 0) + ((w & u) != 0)
graphic = pc[u | v | w] + np.minimum(links, 2)
parity_sign = 1 - 2 * ((pc[u] + pc[v] + pc[w]) % 2)

# A simple cycle uses either two left vertices or all three. For six-cycles,
# orient uniquely by requiring the cyclic left-vertex order to be 0,1,2.
cycles = []
def add_cycle(left, right):
    z = [0] * E
    for i, j in enumerate(right):
        z[6*left[i] + j] = 1
        z[6*left[(i+1) % len(left)] + j] = -1
    cycles.append(z)

for left in it.combinations(range(3), 2):
    for right in it.combinations(range(6), 2):
        add_cycle(left, right)
for right in it.permutations(range(6), 3):
    add_cycle((0, 1, 2), right)
C = np.array(cycles, dtype=np.int32)
cmasks = np.abs(C) @ np.array(bits, dtype=np.int32)
assert len(set(map(int, cmasks))) == 165

def gamma(unbalanced):
    # At most one connected component can contain cycles: two vertex-disjoint
    # cycles would need four left vertices. Its rank increases by exactly one
    # over graphic rank iff it contains an unbalanced simple cycle.
    bad = np.zeros(len(masks), dtype=bool)
    bad[cmasks[unbalanced]] = True
    for bit in bits:
        z = bad.reshape(-1, 2, bit)
        z[:, 1] |= z[:, 0]
    rk = graphic + bad
    r = int(rk[-1])
    cl = masks.copy()
    for bit in bits:
        z = rk.reshape(-1, 2, bit)
        lo = cl.reshape(-1, 2, bit)[:, 0]
        np.bitwise_or(lo, bit, out=lo, where=(z[:, 0] == z[:, 1]))
    flats = np.flatnonzero(cl == masks).astype(np.int32)
    layers = [flats[rk[flats] == h] for h in range(r+1)]
    idx = np.empty(len(masks), dtype=np.int32)
    for layer in layers:
        idx[layer] = np.arange(len(layer), dtype=np.int32)

    # Theorem 4.9 and the minimum-new-element R-labeling of §6.1:
    # count maximal chains by ascents, excluding consecutive or final ascents.
    # A[j] permits either next comparison; B[j] requires a descent after j.
    # Each chain is determined by its distinct labels, so 18!/(18-r)! bounds
    # the counts and signed 64-bit addition is exact.
    D = (r-1)//2 + 1
    A = np.zeros((E, 1, D), dtype=np.int64)
    A[:, 0, 0] = 1
    B = np.zeros_like(A)
    for h in range(r-1, -1, -1):
        layer = layers[h]
        n = len(layer)
        down = np.zeros((n, D), dtype=np.int64)
        newB = np.empty((E, n, D), dtype=np.int64)
        edges = []
        for j, bit in enumerate(bits):
            dst = cl[layer | bit]
            delta = dst ^ layer
            src = np.flatnonzero((delta & (2*bit-1)) == bit)
            dest = idx[dst[src]]
            edges.append((src, dest))
            newB[j] = down
            down[src] += A[j, dest]
        if h == 0:
            g = tuple(map(int, down[0]))
            # Independent constant-term check: crosscut sum for mu(bottom,top).
            mobius = int(parity_sign[rk == r].sum(dtype=np.int64))
            assert g[0] == (-1)**r * mobius
            return r, len(flats), g
        newA = newB.copy()
        up = np.zeros((n, D-1), dtype=np.int64)
        for j in reversed(range(E)):
            newA[j, :, 1:] += up
            src, dest = edges[j]
            up[src] += B[j, dest, :-1]
        A, B = newA, newB

y = sp.Symbol("y")
def variations(signs):
    signs = [a for a in signs if a]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), y, domain=sp.QQ)
    sq = p.sqf_part()
    seq = sq.sturm()
    Vminus = variations([sp.sign(q.LC()) * (-1)**q.degree() for q in seq])
    Vzero = variations([sp.sign(q.eval(0)) for q in seq])
    Vplus = variations([sp.sign(q.LC()) for q in seq])
    return p.degree(), sq.degree(), Vminus, Vzero, Vplus

records = {}
memo_sturm = {}
def test(family, key, unbalanced):
    r, n, g = gamma(unbalanced)
    if g not in memo_sturm:
        memo_sturm[g] = sturm(g)
    cert = memo_sturm[g]
    records[family, key] = r, n, g, cert
    if cert[2] - cert[3] != cert[1] or g[0] <= 0:
        print("CANDIDATE", family, key, "rank, flats, gamma, Sturm:", r, n, g, cert, flush=True)
    return r, n, g, cert

parts = [(6,), (5,1), (4,2), (3,3), (4,1,1), (3,2,1), (2,2,2),
         (3,1,1,1), (2,2,1,1)]
for part in parts:
    types = [i for i, k in enumerate(part) for _ in range(k)]
    exps = np.array([i & 1 for i in types] + [0]*6 + [i >> 1 for i in types])
    result = test("signed", part, ((C @ exps) % 2) != 0)
    print("signed", part, result, flush=True)

g0, g1, g2 = [records["signed", p][2] for p in ((5,1), (4,1,1), (3,2,1))]
print("mixed gamma, constant first:", tuple(a-2*b+c for a,b,c in zip(g0,g1,g2)), flush=True)

base = np.array([0]*6 + [0,0,0,0,1,3] + [0,1,-1,2,0,4])
cs = C @ base
aa, bb = C[:, 7], C[:, 8]
lines = set()
for a,b,c in zip(map(int,aa), map(int,bb), map(int,cs)):
    if a or b:
        d = math.gcd(math.gcd(a,b),c)
        if (a if a else b) < 0:
            d = -d
        lines.add((a//d,b//d,c//d))
lines = sorted(lines)
print("lines a*s+b*t+c=0, grouped by (a,b):",
      {(a,b): [k for i,j,k in lines if (i,j)==(a,b)]
       for a,b in sorted({(i,j) for i,j,k in lines})}, flush=True)

points = {}
for (a,b,c),(d,e,f) in it.combinations(lines,2):
    det = a*e-b*d
    if det and (b*f-c*e) % det == 0 and (c*d-a*f) % det == 0:
        points[(b*f-c*e)//det, (c*d-a*f)//det] = "intersection"
K = 2 + max([abs(c) for _,_,c in lines] + [abs(q) for pt in points for q in pt])
for a,b,c in lines:
    assert max(abs(a),abs(b)) == 1
    pt = (K, (-c-a*K)//b) if b else ((-c)//a, K)
    assert sum(i*pt[0]+j*pt[1]+k == 0 for i,j,k in lines) == 1
    points[pt] = "line"
off = (K, 3*K)
assert all(a*off[0]+b*off[1]+c != 0 for a,b,c in lines)
points[off] = "generic"
print("K, off, rational strata:", K, off, Counter(points.values()), flush=True)

patterns = set()
for pt, kind in points.items():
    s,t = pt
    unbalanced = (aa*s+bb*t+cs) != 0
    signature = np.packbits(unbalanced).tobytes()
    assert signature not in patterns
    patterns.add(signature)
    result = test(kind, pt, unbalanced)
    if kind == "generic":
        print("generic", pt, result, flush=True)

for family in ("intersection","line","generic"):
    rec = {pt: val for (k,pt),val in records.items() if k == family}
    print(family, "rank/Sturm counts", Counter((v[0],v[3]) for v in rec.values()),
          "distinct gamma",len({v[2] for v in rec.values()}),
          "flat range", (min(v[1] for v in rec.values()), max(v[1] for v in rec.values())))
    for fn in (min,max):
        pt = fn(rec, key=lambda x: rec[x][2][0])
        print("constant extremum",pt,rec[pt][2])

def scaled_eval(g, n, d):
    return sum(a*n**j*d**(len(g)-1-j) for j,a in enumerate(g))

quartics = [v[2] for v in records.values() if len(v[2]) == 5]
print("quartics", len(quartics), "distinct",len(set(quartics)))
print("dyadic probes e, min and max of d^4 G(-2^e):")
for e in range(-14, 5):
    n,d = -(1 << max(0,e)), 1 << max(0,-e)
    vals = [scaled_eval(g,n,d) for g in quartics]
    print(e,min(vals),max(vals))
print("elapsed", round(time.monotonic()-start,2), flush=True)
```
