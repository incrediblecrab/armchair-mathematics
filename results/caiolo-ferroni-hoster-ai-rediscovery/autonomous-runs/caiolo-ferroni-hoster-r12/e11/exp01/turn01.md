```python
from itertools import combinations, permutations
from math import comb, gcd
from functools import reduce
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np

def linear_table(cols):
    v = [0]
    for c in cols:
        v += [x ^ c for x in v]
    return v

operators = [(2, 3, 8, 12), (2, 4, 8, 5), (2, 4, 8, 3)]
planes = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)}

def deletion_orbits(T):
    group = []
    for cols in permutations(range(1, 16), 4):
        g = linear_table(cols)
        if len(set(g)) == 16 and all(g[T[1 << i]] == T[cols[i]] for i in range(4)):
            group.append(g)
    remaining = planes.copy()
    reps = [((), 1)]
    while remaining:
        w = min(remaining)
        orbit = {tuple(sorted(g[x] for x in w)) for g in group}
        assert orbit <= remaining
        remaining -= orbit
        reps.append((w, len(orbit)))
    return len(group), reps

# Pack the RREF rows into consecutive bytes, with lowest set bit the pivot.
codes = []
down = [None]
for r in range(9):
    blocks = []
    for piv in combinations(range(8), r):
        slots = [(i, j) for i, p in enumerate(piv) for j in range(p + 1, 8) if j not in piv]
        seq = np.arange(1 << len(slots), dtype=np.uint64)
        c = np.full(len(seq), sum(1 << (8*i + p) for i, p in enumerate(piv)), dtype=np.uint64)
        for b, (i, j) in enumerate(slots):
            c |= ((seq >> b) & 1) << (8*i + j)
        blocks.append(c)
    c = np.sort(np.concatenate(blocks))
    codes.append(c)
    if r:
        adj = np.empty((len(c), (1 << r) - 1), dtype=np.int32)
        col = 0
        for p in range(r):
            row = (c >> (8*p)) & 255
            drop = (c & ((1 << (8*p)) - 1)) | ((c >> (8*p + 8)) << (8*p))
            for m in range(1 << p):
                mult = sum(1 << (8*i) for i in range(p) if m >> i & 1)
                sub = drop ^ (row * mult)
                idx = np.searchsorted(codes[r-1], sub)
                assert np.array_equal(codes[r-1][idx], sub)
                adj[:, col] = idx
                col += 1
        down.append(adj)
print("ambient rank counts:", [len(c) for c in codes], flush=True)

def point_layers(E, last=8):
    n = [np.zeros(1, dtype=np.int16), np.isin(codes[1], list(E)).astype(np.int16)]
    valid = [np.ones(1, dtype=bool), n[1] > 0]
    for r in range(2, last + 1):
        a = n[-1][down[r]]
        div = (1 << (r-1)) - 1
        total = a.sum(axis=1, dtype=np.int32)
        assert not np.any(total % div)
        n.append((total // div).astype(np.int16))
        # E intersect U spans U iff it is not contained in any hyperplane of U.
        valid.append(a.max(axis=1) < n[-1])
    return n, valid

def flag_counts(valid):
    f = [0]*128
    def visit(i, mask, v):
        f[mask] = int(v.sum())
        for j in range(i+1, 8):
            # Each i-space in a j-space lies in precisely 2^(j-i)-1 of its hyperplanes.
            div = (1 << (j-i)) - 1
            v = v[down[j]].sum(axis=1, dtype=np.int64)
            if div != 1:
                assert not np.any(v % div)
                v //= div
            visit(j, mask | (1 << (j-1)), v * valid[j])
    visit(0, 0, np.ones(1, dtype=np.int64))
    return f

def add_geometric(out, poly, mult, degree):
    # Add mult * poly * (1+x+...+x^degree).
    for i, a in enumerate(poly):
        a *= mult
        for l in range(i, i + degree + 1):
            out[l] += a

# Contributions to (A^{-1})_{0,(F,S)} per fixed strict projected base chain
# and fixed coloop endpoint S, |S|=s. mask may include the original rank-8 top.
D = {}
for mask in range(256):
    j = mask.bit_length()
    if mask:
        prev = mask ^ (1 << (j-1))
        gap = j - prev.bit_length()
    for s in range(9):
        out = [0]*(j+s+1)
        if mask == s == 0:
            out[0] = 1
        for t in range(s):
            d = s-t
            add_geometric(out, D[mask,t], (-1)**(d+1)*comb(s,t), d)
        if mask:
            for t in range(s+1):
                d = gap+s-t
                add_geometric(out, D[prev,t], (-1)**(d+1)*comb(s,t), d)
        D[mask,s] = out

def all_chow(f):
    agg = {(j,s): [0]*(j+s+1) for j in range(9) for s in range(9)}
    for mask in range(256):
        count = f[mask & 127]
        for s in range(9):
            a = agg[mask.bit_length(),s]
            for i, v in enumerate(D[mask,s]):
                a[i] += count*v
    for k in range(9):
        for r in range(8, 9+k):
            h = [0]*r
            for s in range(k+1):
                for j in range(min(9,r-s)):
                    d = r-j-s
                    # Z_gap - A_gap = (-1)^(gap+1) * (1+...+x^(gap-1)).
                    add_geometric(h, agg[j,s], comb(k,s)*(-1)**(d+1), d-1)
            assert h == h[::-1] and h[0] > 0
            yield k, r, h

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = reduce(gcd, a, 0)
    return [v//g for v in a]

def sturm(h):
    seq = [prim(h[:]), prim([i*h[i] for i in range(1,len(h))])]
    while True:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            g = gcd(a[-1],b[-1])
            u = abs(b[-1])//g
            v = a[-1]//g * (1 if b[-1] > 0 else -1)
            a = [z*u for z in a]
            for i,z in enumerate(b):
                a[shift+i] -= v*z
            a = prim(a)
        if not a:
            break
        seq.append([-z for z in a])
    def variations(vals):
        signs = [z > 0 for z in vals if z]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (len(h)-len(seq[-1]),
            variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]),
            variations([p[-1] for p in seq]))

def gamma(h):
    n = len(h)-1
    g = []
    for i in range(n//2+1):
        g.append(h[i]-sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)))
    return g

stats = Counter()
gammas = defaultdict(list)
seeds = labelled = 0
for typ, cols in enumerate(operators):
    T = linear_table(cols)
    C = [{v for v in range(1,16)}, {v << 4 for v in range(1,16)},
         {v | (v << 4) for v in range(1,16)}, {v | (T[v] << 4) for v in range(1,16)}]
    assert len(set.union(*C)) == 60
    meet = np.logical_and.reduce([point_layers(c,4)[0][4] == 3 for c in C])
    invariant = sum(tuple(sorted(T[v] for v in w)) == w for w in planes)
    order, reps = deletion_orbits(T)
    print("T columns", cols, "centralizer", order, "deletion reps and orbit sizes", reps, flush=True)
    for W, orbit in reps:
        E = set.union(*C) - {v | (T[v] << 4) for v in W}
        _, valid = point_layers(E)
        assert valid[8][0]
        if not W:
            exceptional = int(np.count_nonzero(meet & valid[4]))
            assert exceptional == invariant == (5,1,0)[typ]
            print("full exceptional flats", exceptional, flush=True)
        f = flag_counts(valid)
        beta = f[:]
        for i in range(7):
            for m in range(128):
                if m & (1 << i):
                    beta[m] -= beta[m ^ (1 << i)]
        independent_g = [0]*4
        for m in range(64):
            if not (m & (m << 1)):
                independent_g[m.bit_count()] += beta[127 ^ m]
        seeds += 1
        labelled += orbit
        for k,r,h in all_chow(f):
            sf, vm, vz, vp = sturm(h)
            stats[r,sf,vm,vz,vp] += 1
            g = gamma(h)
            gammas[r].append(g)
            if k == 0:
                assert g == independent_g
                print("base",typ,W,"flat ranks", [int(a.sum()) for a in valid],
                      "H ascending half",h[:4],"Sturm",(sf,vm,vz,vp),flush=True)
            if vm-vz < sf:
                print("COUNTEREXAMPLE columns,W,k,r,H ascending,sqfree degree,V(-inf,0,+inf):",
                      cols,W,k,r,h,sf,(vm,vz,vp),flush=True)
            if typ == 0 and not W and (k,r) == (8,16):
                print("rank-16 full first T, ascending half:",h[:8], "Sturm",(sf,vm,vz,vp),flush=True)

print("seed count", seeds, "labelled seeds", labelled, "tests", sum(stats.values()))
print("counts (rank,squarefree degree,Vminus,Vzero,Vplus):",sorted(stats.items()))
for r, gs in sorted(gammas.items()):
    d = len(gs[0])-1
    if not all(g[0] > 0 and g[-1] > 0 for g in gs):
        continue
    sep = []
    for e in range(-48,49):
        q = Fraction(2)**e
        a,b = -q.numerator,q.denominator
        weights = [a**i*b**(d-i) for i in range(d+1)]
        sign = (-1)**(len(sep)+1)
        if all(sign*sum(v*w for v,w in zip(g,weights)) > 0 for g in gs):
            sep.append(str(-q))
            if len(sep) == d-1:
                break
    print("rank",r,"common dyadic separators from 0:",sep,"complete",len(sep)==d-1)
```
