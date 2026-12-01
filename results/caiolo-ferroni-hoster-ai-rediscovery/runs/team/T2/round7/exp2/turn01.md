```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

edges = list(combinations(range(1, 6), 2))
p, q, s = 1 << 10, 1 << 11, 1 << 12

def graphic_rank(mask):
    parts = list(range(6))
    rank = 0
    for i, (a, b) in enumerate(edges):
        if mask >> i & 1 and parts[a] != parts[b]:
            u, v = parts[a], parts[b]
            parts = [u if x == v else x for x in parts]
            rank += 1
    return rank

def closures(r):
    ids = np.arange(len(r))
    c = ids.copy()
    for i in range((len(r)-1).bit_length()):
        b = 1 << i
        c |= b * (r[ids | b] == r)
    return c

def extend(r, c, hypers):
    assert all(c[h] == h and r[h] == 3 for h in hypers)
    assert all(r[a & b] <= 1 for a, b in combinations(hypers, 2))
    inc = ~np.isin(c, [*hypers, len(r)-1])
    return np.concatenate([r, r+inc])

def split(i, j):
    return sum(1 << k for k, (a,b) in enumerate(edges)
               if (a in (i,j)) == (b in (i,j)))

r0 = np.array([graphic_rank(u) for u in range(p)], dtype=np.int16)
r1 = extend(r0, closures(r0), [split(1,j) for j in (2,3,4,5)])
r2 = extend(r1, closures(r1), [split(i,j) for i,j in combinations((2,3,4),2)])
c2 = closures(r2)
hp = [h for h in range(s) if r2[h] == 3 and c2[h] == h]
aa = [h for h in hp if h & p and not h & q]
bb = [h for h in hp if h & q and not h & p]
pairs = [(a,b) for a in aa for b in bb if r2[a & b] <= 1]
print("post-pq hyperplanes, p-only, q-only, eligible:", len(hp), len(aa), len(bb), len(pairs))
print("intersection ranks:", sorted(Counter(int(r2[a&b]) for a,b in pairs).items()))

maps = []
for perm in permutations((2,3,4)):
    v = dict(zip((1,2,3,4,5), (1,*perm,5)))
    bits = [1 << edges.index(tuple(sorted((v[a],v[b])))) for a,b in edges] + [p,q]
    m = [0]*s
    for u in range(1,s):
        b = u & -u
        m[u] = m[u^b] | bits[b.bit_length()-1]
    assert np.array_equal(r2[m], r2)
    maps.append(m)
def canon(a,b):
    return min((m[a],m[b]) for m in maps)
orbits = Counter(canon(a,b) for a,b in pairs)
print("S3 pair orbits:", len(orbits), flush=True)

N = 2*s
top = N-1
ids = np.arange(N)
sizes = np.array([u.bit_count() for u in range(N)], dtype=np.int16)

def dual_levels(r):
    d = sizes - 4 + r[::-1]
    assert d[0] == 0 and d[top] == 9
    flat = closures(d) == ids
    cyclic = np.ones(N, dtype=bool)
    for i in range(13):
        b = 1 << i
        cyclic &= ((ids & b) == 0) | (r[ids & ~b] == r)
    assert np.array_equal(flat, cyclic[::-1])
    return [np.flatnonzero(flat & (d == j)) for j in range(10)]

def zeta(v):
    trailing = v.shape[1:]
    for i in range(13):
        a = v.reshape((-1, 2, 1 << i) + trailing)
        a[:,1] += a[:,0]

def flags_gamma(levels):
    # Every rank-selected chain extends to a maximal chain, determined
    # by its 9 distinct cover labels. Thus int64 suffices for flag counts.
    f = [0]*256
    f[0] = 1
    def visit(last, mask, sums):
        for j in range(last+1, 9):
            idx = levels[j]
            vals = sums[idx]
            t = mask | (1 << (j-1))
            f[t] = int(vals.sum())
            if j < 8:
                v = np.zeros(N, dtype=np.int64)
                v[idx] = vals
                zeta(v)
                visit(j,t,v)
    visit(0,0,np.ones(N,dtype=np.int64))
    beta = f.copy()
    for i in range(8):
        for t in range(256):
            if t >> i & 1:
                beta[t] -= beta[t ^ (1 << i)]
    assert min(beta) >= 0
    g = [0]*5
    for u in range(128):
        if not (u & (u << 1)):
            g[u.bit_count()] += beta[255 ^ u]
    return tuple(g)

def expand(g):
    h = [0]*9
    for k,c in enumerate(g):
        for j in range(9-2*k):
            h[j+k] += c*comb(8-2*k,j)
    return tuple(h)

def subflat_chow(levels):
    # Propositions 4.6 and 4.7. Bound each fixed-width accumulation.
    F = np.zeros((N,10),dtype=np.int64)
    F[0,0] = 1
    lim = 2**63-1
    for j in range(9):
        idx = levels[j]
        vals = F[idx,:j+1]
        bound = int(np.abs(vals).max()) * len(idx)
        assert bound < lim
        v = np.zeros((N,j+1),dtype=np.int64)
        v[idx] = vals
        zeta(v)
        for k in range(j+1,10):
            ix = levels[k]
            gap = k-j
            old = F[ix].copy()
            assert int(np.abs(old).max()) + (gap+1)*bound < lim
            term = v[ix] if gap % 2 else -v[ix]
            for t in range(gap+1):
                old[:,t:t+j+1] += term
            F[ix] = old
    h = [0]*10
    for j,idx in enumerate(levels):
        gap = 9-j
        for t in range(j+1):
            h[t+gap] += (-1)**gap * sum(map(int,F[idx,t]))
    assert h.pop() == 0
    return tuple(h)

@lru_cache(None)
def calculate(key):
    a,b = key
    r = extend(r2,c2,[h for h in (a,b) if h])
    levels = dual_levels(r)
    g = flags_gamma(levels)
    if a and b:
        assert expand(g) == subflat_chow(levels)
    return g

groups = defaultdict(list)
for pair,weight in sorted(orbits.items()):
    groups[calculate(pair)].append((pair,weight))

def names(mask):
    return tuple([f"{a}{b}" for i,(a,b) in enumerate(edges) if mask >> i & 1] +
                 [u for bit,u in ((p,"p"),(q,"q"),(s,"s")) if mask & bit])

z = sp.symbols("z")
def variations(signs):
    nz = [v for v in signs if v]
    return sum(a != b for a,b in zip(nz,nz[1:]))

sturm_counts = Counter()
for g,entries in sorted(groups.items()):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    sf = P.sqf_part()
    seq = sf.sturm()
    vm = variations([sp.sign(t.LC())*(-1)**t.degree() for t in seq])
    v0 = variations([sp.sign(t.eval(0)) for t in seq])
    w = sum(weight for _,weight in entries)
    sturm_counts[(P.degree(),sf.degree(),vm,v0)] += w
    if vm-v0 < sf.degree():
        a,b = entries[0][0]
        print("DEFICIT",names(a),names(b),g,expand(g),vm,v0,flush=True)
print("distinct quartics:",len(groups),"Sturm (deg,sqfdeg,V-inf,V0):",dict(sturm_counts))
print("coefficients ascending; coordinate minima/maxima:",
      [(min(c),max(c)) for c in zip(*groups)])
for g,entries in sorted(groups.items())[:25]:
    (a,b),_ = entries[0]
    print("g",g,"placements",sum(w for _,w in entries),"example",names(a),names(b))
sample = min(orbits)
print("sample",tuple(map(names,sample)),"expanded",expand(calculate(sample)))

def cleared(g,t):
    a,b = t.as_integer_ratio()
    return sum(c*a**i*b**(4-i) for i,c in enumerate(g))

# Find common simple rational separators by increasing denominator.
grid = sorted({Fraction(-a,b) for b in range(1,257) for a in range(1,2*b+1)})
runs = []
for t in grid:
    values = [cleared(g,t) for g in groups]
    sign = 1 if min(values)>0 else -1 if max(values)<0 else 0
    if not runs or runs[-1][0] != sign:
        runs.append((sign,[]))
    runs[-1][1].append(t)
rep_cuts = [(sign,min(ts,key=lambda t:(t.denominator,abs(t.numerator)))) for sign,ts in runs if sign]
print("common sign runs on rational grid:",rep_cuts)
cuts = None
for i, (sign,t) in enumerate(rep_cuts):
    if sign != -1:
        continue
    for j in range(i+1,len(rep_cuts)):
        if rep_cuts[j][0] == 1:
            neg = [x for sig,x in rep_cuts[j+1:] if sig == -1]
            if neg:
                cuts = (t,rep_cuts[j][1],neg[0])
                break
    if cuts:
        break
if cuts:
    print("cuts increasing",cuts,"signed minima (leading, three cleared cuts, constant)",
          [min(g[-1] for g in groups)] +
          [min(sig*cleared(g,t) for g in groups) for sig,t in zip((-1,1,-1),cuts)] +
          [min(g[0] for g in groups)],flush=True)

# Controls for the proposed interaction: same s, but on neither or only
# one of the selected hyperplanes. No change of ground set or dual rank.
base = calculate((0,0))
def difference(a,b):
    both = calculate(canon(a,b))
    ga,gb = calculate(canon(a,0)),calculate(canon(0,b))
    return tuple(v-x-y+w for v,x,y,w in zip(both,ga,gb,base))
mixed = Counter()
for (a,b),w in orbits.items():
    mixed[difference(a,b)] += w
print("free-s control",base,"mixed second differences",mixed.most_common(20))
print("single A increments",sorted({tuple(x-y for x,y in zip(calculate(canon(a,0)),base)) for a in aa}))
print("single B increments",sorted({tuple(x-y for x,y in zip(calculate(canon(0,b)),base)) for b in bb}))
```
