```python
from itertools import combinations, permutations
from functools import cache
from operator import itemgetter
from math import comb, gcd
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

start = monotonic()
BITS = 192
B = 1 << BITS
MASK = B - 1
N = 32
C = [[comb(i, j) for j in range(i + 1)] for i in range(N + 1)]

def unpack(v, length):
    assert 0 <= v < (1 << (BITS * length))
    return tuple((v >> (BITS * j)) & MASK for j in range(length))

def gamma(h, q):
    a = unpack(h, q)
    assert a == a[::-1]
    L = q - 1
    g = []
    for j in range(L // 2 + 1):
        g.append(a[j] - sum(g[k] * C[L - 2*k][j-k] for k in range(j)))
    assert all(0 <= v < B for v in g)
    return sum(v << (BITS*j) for j, v in enumerate(g))

# Blocks: constrained point, rest of constrained line, outside.
def rank(i, j, k):
    return min(3, min(2, min(1, i) + j) + k)

# Props. 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
# The upper intervals of the dual flat lattice are duals of cyclic restrictions.
# Evaluate at B exactly; H*(1) <= 2^31 * 32^32 < B by Thm. 4.9.
H = {(0, 0, 0): (0, 1)}
G = {}
for n in range(1, N + 1):
    for i in range(n + 1):
        for j in range(n - i + 1):
            k = n - i - j
            r = rank(i, j, k)
            if ((i and rank(i-1, j, k) < r) or
                (j and rank(i, j-1, k) < r) or
                (k and rank(i, j, k-1) < r)):
                continue
            q = n - r
            sums = [0] * q
            for a, ia in enumerate(C[i]):
                for b, jb in enumerate(C[j]):
                    weight = ia * jb
                    for c, kc in enumerate(C[k]):
                        entry = H.get((a, b, c))
                        if entry is not None:
                            s, h = entry
                            assert s < q
                            sums[s] += weight * kc * h
            v = ((-1)**q * (B-1)) << (BITS*q)
            for s, h in enumerate(sums):
                d = q - s
                v -= (-1)**d * ((h << (BITS*(d+1))) - h)
            h, rem = divmod(v, B-1)
            assert rem == 0
            H[i, j, k] = q, h
            if r == 3 and n >= 7:
                G[n, i, i+j] = gamma(h, q)
print("cyclic occupancy states, rank-3 model rows:", len(H), len(G), flush=True)

fano = tuple(t for t in combinations(range(7), 3)
             if (t[0]+1) ^ (t[1]+1) == t[2]+1)
removed = (0, 1, 2)
lines = (fano, tuple(t for t in fano if t != removed) + tuple(combinations(removed, 2)))
groups = []
for ls in lines:
    target = set(ls)
    groups.append([p for p in permutations(range(7))
                   if all(tuple(sorted(p[i] for i in t)) in target for t in ls)])
assert list(map(len, groups)) == [168, 24]
getlines = [[itemgetter(*t) for t in ls] for ls in lines]

@cache
def linecost(n, *sizes):
    l = sum(sizes)
    delta = G[n, 0, l] - G[n, 0, 0]
    return delta + sum(G[n, p, l] - G[n, p, p] - delta for p in sizes if p > 1)

def pointbase(n, m):
    u = G[n, 0, 0]
    return u + sum(G[n, p, p] - u for p in m if p > 1)

def assemble(n, t, m, base):
    return base + sum(linecost(n, *get(m)) for get in getlines[t])

# Independent check on the actual dual flats, using Definitions 2.4, 2.8, 3.1.
def direct(t, m):
    n = sum(m)
    E = (1 << n) - 1
    cls = [((1 << p)-1) << sum(m[:i]) for i, p in enumerate(m)]
    lm = [sum(1 << i for i in l) for l in lines[t]]
    def primal(X):
        s = sum(1 << i for i, cl in enumerate(cls) if cl & X)
        if s.bit_count() <= 1:
            return s.bit_count()
        return 2 if any(s & l == s for l in lm) else 3
    r = [f.bit_count() - 3 + primal(E ^ f) for f in range(E+1)]
    flats = [f for f in range(E+1)
             if all(r[f | (1 << i)] > r[f] for i in range(n) if not (f >> i) & 1)]
    h = {E: 1}
    for s in reversed(flats[:-1]):
        mus = {s: (1, 1)}
        v = 0
        for u in flats:
            if u == s or (u & s) != s:
                continue
            d = r[u] - r[s]
            mu = rev = 0
            for w, (mw, shifted) in mus.items():
                if w & u == w:
                    mu -= mw
                    rev += shifted
            shifted = mu << (BITS*d)
            mus[u] = mu, shifted
            ker, rem = divmod((-1)**d * (rev + shifted), B-1)
            assert rem == 0
            v += ker * h[u]
        h[s] = v
    return len(flats), h[0]

m = (2, 2, 2, 1, 1, 1, 1)
for t in range(2):
    nf, h = direct(t, m)
    g = assemble(10, t, m, pointbase(10, m))
    assert gamma(h, 7) == g
    print("direct check: template, multiplicities, flats, H*, gamma:",
          t, m, nf, unpack(h, 7), unpack(g, 4), flush=True)

def partitions(n, k, lo=1):
    if k == 1:
        if n >= lo:
            yield (n,)
        return
    for a in range(lo, n//k + 1):
        for rest in partitions(n-a, k-1, a):
            yield (a,) + rest

@cache
def reps(t, pattern):
    pool = set(permutations(pattern))
    ans = []
    while pool:
        a = next(iter(pool))
        orbit = {tuple(a[i] for i in p) for p in groups[t]}
        pool.difference_update(orbit)
        ans.append((min(orbit), len(orbit)))
    return sorted(ans)

# Save compact, non-executable records so a timed-out Sturm batch need not
# regenerate models or orbit representatives. Header = template, seven masses, orbit size.
directory = Path(mkdtemp(prefix="fano-dual-chow-"))
counts = {}
for n in range(7, N+1):
    degree = (n-4)//2
    width = (BITS//8)*(degree+1)
    count = [0, 0]
    labelled = [0, 0]
    extremes = [[], []]
    with (directory / str(n)).open("wb") as out:
        for part in partitions(n, 7):
            values = tuple(sorted(set(part)))
            pattern = tuple(values.index(a) for a in part)
            base = pointbase(n, part)
            for t in range(2):
                for prof, weight in reps(t, pattern):
                    m = tuple(values[j] for j in prof)
                    g = assemble(n, t, m, base)
                    assert g > 0 and g & MASK and g >> (BITS*degree)
                    out.write(bytes((t, *m, weight)) + g.to_bytes(width, "little"))
                    count[t] += 1
                    labelled[t] += weight
                    if n == N:
                        extremes[t].append(g & MASK)
    assert labelled == [comb(n-1, 6)]*2
    counts[n] = count
print("orbit counts by n, ordered Fano/relaxation:", counts, flush=True)
print("n=32 gamma constant ranges:", [(min(e), max(e)) for e in extremes], flush=True)
print("record directory:", directory, "setup seconds:", round(monotonic()-start, 2), flush=True)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    d = gcd(*a)
    return [v//d for v in a] if d > 1 else a

def negative_remainder(a, b):
    if len(a) == len(b)+1:
        # -lc(b)^2 rem(a,b), hence the Sturm sign is unchanged.
        u, v = a[-1], a[-2]
        l, k = b[-1], b[-2]
        ll, ul, w = l*l, u*l, v*l-u*k
        row = [w*b[0] - ll*a[0]]
        row.extend(w*b[i] + ul*b[i-1] - ll*a[i] for i in range(1, len(b)-1))
        return primitive(row)
    a = a[:]
    while len(a) >= len(b):
        off = len(a)-len(b)
        l = abs(b[-1])
        u = a[-1] if b[-1] > 0 else -a[-1]
        a = [l*v for v in a[:off]] + [l*v-u*w for v,w in zip(a[off:-1], b[:-1])]
        while a and not a[-1]:
            a.pop()
    return primitive([-v for v in a])

def variations(signs):
    s = [v > 0 for v in signs if v]
    return sum(a != b for a,b in zip(s, s[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1, len(a))])
    inf, zero = [], []
    while a:
        inf.append((-1)**(len(a)-1)*a[-1])
        zero.append(a[0])
        if len(a) == 1:
            break
        if not b:
            import sympy as sp
            x = sp.Symbol("x")
            f = sp.Poly.from_list(list(reversed(g)), x, domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int, reversed(f.all_coeffs()))))
        a, b = b, negative_remainder(a, b) if len(b) > 1 else []
    return len(g)-1, variations(inf), variations(zero)

assert sturm((4, 8, 5, 1)) == (2, 2, 0)  # (z+1)(z+2)^2
assert sturm((1, 0, 1))[1:] == (1, 1)

def scan():
    repeated = 0
    for n in range(7, N+1):
        degree = (n-4)//2
        stride = 9 + (BITS//8)*(degree+1)
        with (directory / str(n)).open("rb") as f:
            for index in range(sum(counts[n])):
                if index % 128 == 0 and monotonic()-start > 247:
                    print("RESUME n, zero-based record:", n, index,
                          "repeated so far:", repeated, flush=True)
                    return False
                row = f.read(stride)
                assert len(row) == stride
                g = unpack(int.from_bytes(row[9:], "little"), degree+1)
                sd, vm, vz = sturm(g)
                repeated += sd < degree
                if vm-vz != sd:
                    print("HIT: n, template, masses, gamma, squarefree degree, V(-inf), V(0):",
                          n, row[0], tuple(row[1:8]), g, sd, vm, vz, flush=True)
                    return False
            assert not f.read(1)
        print("Sturm pass:", n, counts[n], "degree:", degree,
              "cumulative repeated:", repeated, flush=True)
    return True

if scan():
    print("COMPLETE: all records passed", flush=True)
    for n in counts:
        (directory / str(n)).unlink()
    directory.rmdir()
```
