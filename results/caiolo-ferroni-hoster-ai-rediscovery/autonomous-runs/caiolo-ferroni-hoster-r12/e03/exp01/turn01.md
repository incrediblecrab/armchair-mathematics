```python
from itertools import combinations, permutations, product
from math import comb, prod
from operator import mul
from fractions import Fraction
from collections import defaultdict, Counter
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
X = sp.Symbol("x")
weights = [(1, 2), (1, 3), (2, 2)]
excesses = [(0, 1, 3, 7, 15), (16, 0, 9, 1, 4),
            (1, 8, 64, 512, 4096), (0, 0, 0, 0, 0)]

def placements(equal):
    out = set()
    for P in combinations((1, 2, 3, 4), 2):
        for Q in combinations((2, 3, 4, 5), 2):
            orbit = []
            for mid in permutations((2, 3, 4)):
                for swap in range(1 + equal):
                    p = (0, 5 if swap else 1, *mid, 1 if swap else 5)
                    pair = tuple(tuple(sorted(p[i] for i in D)) for D in (P, Q))
                    orbit.append(pair[::-1] if swap else pair)
            out.add(min(orbit))
    return sorted(out)

def mask(pair):
    return sum(1 << (i-1) for i in pair)

def v(S, D, P):
    T = S & D
    return (0, 2, 4 if T == P else 3, 4, 4)[T.bit_count()]

def geometry(a, b, P, Q):
    c = [a*v(S, 15, mask(P)) + b*v(S, 30, mask(Q)) for S in range(32)]
    assert all(c[S] + c[T] >= c[S | T] + c[S & T]
               for S in range(32) for T in range(32))
    caps = tuple(c[1 << i] for i in range(5))
    shape = tuple(u+1 for u in caps)
    grid = np.indices(shape, dtype=np.int16)
    rank = np.full(shape, c[31], dtype=np.int16)
    for S in range(32):
        z = np.full(shape, c[S], dtype=np.int16)
        for i in range(5):
            if not (S >> i & 1):
                z += grid[i]
        np.minimum(rank, z, out=rank)
    flat = np.ones(shape, dtype=bool)
    for i in range(5):
        lo, hi = [slice(None)]*5, [slice(None)]*5
        lo[i], hi[i] = slice(None, -1), slice(1, None)
        flat[tuple(lo)] &= rank[tuple(lo)] < rank[tuple(hi)]
    coords = list(product(*(range(n) for n in shape)))
    strides = tuple(prod(shape[i+1:]) for i in range(5))
    return caps, coords, strides, rank.ravel().tolist(), flat.ravel().tolist()

def chow(geom, r, exc):
    caps, coords, strides, rank, flat = geom
    m = tuple(u+e for u,e in zip(caps, exc))
    # Every coefficient is <= 2^(r-1) times the number of maximal chains,
    # and a chain is determined by its ordered sequence of new minimum labels.
    bits = 2 + (r+1)*(1 + sum(m).bit_length())
    B = 1 << bits
    split = (r+2)*bits
    modulus = 1 << split
    lowmask, half = modulus-1, modulus//2
    ones = [((B**(d+1))-1)//(B-1) for d in range(r+1)]
    W = [[[comb(m[i]-t, j-t) if j < u else 1 for j in range(t+1, u+1)]
          for t in range(u+1)] for i,u in enumerate(caps)]
    N = len(coords)
    columns = [[0]*N for _ in range(5)]
    # At B, encode both w_g=(-1)^rk(g) h_g and B^rk(g) w_g.
    # columns[i] sums over the last 4-i coordinates with the prefix fixed.
    # Separate out the top analytically; all other source flats have rank < r.
    for idx in range(N-1, -1, -1):
        k = rank[idx]
        if k >= r:
            continue
        f = coords[idx]
        tail = [0]*6
        for i in range(4, -1, -1):
            t, step = f[i], strides[i]
            w = W[i][t]
            tail[i] = tail[i+1]
            if w:
                vals = columns[i][idx+step:idx+(len(w)+1)*step:step]
                tail[i] += sum(map(mul, w, vals))
        packed = 0
        if flat[idx]:
            U = tail[0] & lowmask
            if U >= half:
                U -= modulus
            V = (tail[0] - U) >> split
            num = ((V >> (bits*k)) << bits) - U
            correction, rem = divmod(num, B-1)
            assert rem == 0
            value = (-1)**(r+1)*ones[r-k-1] - correction
            packed = value + (value << (split + bits*k))
        for i in range(5):
            columns[i][idx] = tail[i+1] + packed
    H = [(value >> (bits*j)) & (B-1) for j in range(r)]
    assert value >> (bits*r) == 0 and H == H[::-1] and H[0] > 0
    return m, H

def direct_at_two(geom, r, m):
    caps, coords, _, ranks, flags = geom
    flats = [(k, f) for k,f,yes in zip(ranks,coords,flags) if yes and k < r]
    above = [(r, caps, 1)]
    for k,f in sorted(flats, reverse=True):
        h = (-2)**(r-k)
        for j,g,hg in above:
            if j == k or not all(u <= v for u,v in zip(f,g)):
                continue
            n = prod(comb(mi-u,v-u) for u,v,ci,mi in zip(f,g,caps,m) if v != ci)
            h -= n * (-1)**(j-k) * (2**(j-k+1)-1) * hg
        above.append((k,f,h))
    return h

def gamma(H):
    n = len(H)-1
    G = []
    for j in range(n//2+1):
        G.append(H[j]-sum(c*comb(n-2*i,j-i) for i,c in enumerate(G)))
    assert all(H[j] == sum(c*comb(n-2*i,j-i) for i,c in enumerate(G)
                            if i <= j <= n-i) for j in range(n+1))
    return G

def sturm(coeff):
    p = sp.Poly.from_list(coeff[::-1], X, domain=sp.QQ)
    s = p.sqf_part()
    seq = [s, s.diff()]
    while not seq[-1].is_zero:
        rem = -seq[-2].rem(seq[-1])
        if rem.is_zero:
            break
        seq.append(rem.clear_denoms(convert=True)[1].primitive()[1].to_field())
    seq = [q for q in seq if not q.is_zero]
    def var(vals):
        signs = [z > 0 for z in vals if z != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (p.degree(), s.degree(),
            var([(-1)**q.degree()*q.LC() for q in seq]),
            var([q.TC() for q in seq]), var([q.LC() for q in seq]))

mesh = sorted({-Fraction(n,16)*Fraction(2)**p
               for n in range(16,32) for p in range(-18,8)})
common, histogram, distinct = {}, Counter(), defaultdict(set)
polys = {}
def signs_on_mesh(G):
    ans = []
    for t in mesh:
        u,vv = t.numerator,t.denominator
        z,powv = G[-1],1
        for c in G[-2::-1]:
            powv *= vv
            z = z*u + c*powv
        ans.append((z > 0)-(z < 0))
    return ans

def separators(r):
    d = (r-1)//2
    runs = [[(-1)**d, []]]
    for t,sg in zip(mesh,common[r]):
        if not sg:
            continue
        if sg != runs[-1][0]:
            runs.append([sg, []])
        runs[-1][1].append(t)
    if runs[-1][0] != 1:
        runs.append([1, []])
    if len(runs) != d+1:
        return None
    return [str(min(ts, key=lambda t: abs(t.numerator)+t.denominator))
            for _,ts in runs[1:-1]]

templates = {}
for a,b in weights:
    reps = placements(a == b)
    print("placements", (a,b), reps, flush=True)
    for P,Q in reps:
        templates[a,b,P,Q] = geometry(a,b,P,Q)

def run():
    tested = 0
    for ei,exc in enumerate(excesses):
        for r in (9,15,12,10,14,11,13):
            for (a,b,P,Q),geom in templates.items():
                if r > 4*(a+b):
                    continue
                if monotonic()-start > 265:
                    print("time cutoff before", (ei,r,a,b,P,Q), flush=True)
                    return
                m,H = chow(geom,r,exc)
                if tested == 0:
                    assert direct_at_two(geom,r,m) == sum(c*2**i for i,c in enumerate(H))
                G = gamma(H)
                cert = sturm(G)
                key = (a,b,r,ei)
                histogram[r,cert] += 1
                distinct[key].add(tuple(G))
                tested += 1
                if cert[1] != cert[2]-cert[4] or cert[2]-cert[3] != cert[1] or min(G) <= 0:
                    full = sturm(H)
                    print("INSPECT", (a,b,P,Q,r,m), "H ascending", H,
                          "gamma", G, "Sturm(deg,sqf,V-inf,V0,V+inf)", cert, full, flush=True)
                    if full[2]-full[4] < full[1]:
                        return
                ss = signs_on_mesh(G)
                if r not in common:
                    common[r] = ss
                else:
                    common[r] = [u if u == v else 0 for u,v in zip(common[r],ss)]
                if (r,ei) not in polys:
                    polys[r,ei] = (a,b,P,Q,m,G)
                    if ei == 0 and r in (9,15):
                        print("example", r, polys[r,ei], "H ascending", H, "Sturm", cert, flush=True)
            print("finished excess index/rank", ei,r,"cumulative",tested,
                  "seconds",round(monotonic()-start,1), flush=True)

run()
print("histogram (r,(degree,squarefree degree,V-inf,V0,V+inf))", sorted(histogram.items()))
for r in sorted(common):
    print("rank",r,"common interior separators",separators(r))
print("distinct polynomial counts by (a,b,r,excess index)",
      sorted((k,len(v)) for k,v in distinct.items()))
```
