```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod
import sympy as sp

x = sp.Symbol("x")
SHIFT = 224
B = 1 << SHIFT
MAXN = 40
assert (1 << MAXN) * factorial(MAXN) < B
C = [[comb(i, j) if j <= i else 0 for j in range(MAXN + 1)]
     for i in range(MAXN + 1)]

# All binary subspaces, represented by masks of their nonzero vectors.
spaces = {frozenset({0})}
for v in range(1, 16):
    spaces |= {s | frozenset(u ^ v for u in s) for s in spaces}
V = sorted((sum(1 << (u-1) for u in s if u) for s in spaces),
           key=lambda s: (s.bit_count(), s))
dim = [(s.bit_count()+1).bit_length()-1 for s in V]
below = [[i for i, u in enumerate(V) if u & v == u] for v in V]
points = [[i for i in range(15) if v >> i & 1] for v in V]
rel = []
for v in range(len(V)):
    row = []
    for w in below[v][:-1]:
        mids = []
        for u in below[v]:
            if V[w] & V[u] == V[w]:
                d = dim[v]-dim[u]
                mids.append((u, (-1)**d * 2**comb(d, 2)))
        row.append((w, mids))
    rel.append(row)
assert len(V) == 67 and dim[-1] == 4

ind = []
for k in range(5):
    for t in combinations(range(1, 16), k):
        s = {0}
        for u in t:
            s |= {u ^ z for z in s}
        if len(s) == 1 << k:
            ind.append(((-1)**k, tuple(u-1 for u in t)))

# For a subset D, put h(D)=H*_[E\D,E] if D is cyclic and 0 otherwise.
# L H*=Z gives, for EVERY subset S, including noncyclic ones,
#   sum_{D subset S} (-1)^d [d+1]_x h(D) = (-x)^nullity(S),
# where d=nullity(S)-nullity(D). Indeed, removing the coloops of S
# leaves its nullity and its collection of cyclic subsets unchanged.
#
# A[v][k] aggregates h(S) over k-element sets spanning v. For a fixed
# j-element D spanning w, the number of k-element supersets spanning v is
# sum_{w<=u<=v} mu(u,v) binom(n_u-j,k-j). This is the binomially weighted
# inclusion count, aggregated over whole vector subspaces, not an
# assumption that all restrictions with equal size and span are isomorphic.
A = [(1,)]
dims = [0]
memo = {}

def solve_space(dv, n, sig):
    key = dv, n, sig
    if key in memo:
        return memo[key]
    hist0 = dict(sig)[0]
    rhs = [0]*(n+1)
    for k in range(dv, n+1):
        count = sum(w*C[m][k] for m, w in hist0)
        rhs[k] = ((-1)**(k-dv)*count*(B-1)) << (SHIFT*(k-dv))
    for src, hist in sig:
        codim = dv-dims[src]
        for j, a in enumerate(A[src]):
            if not a:
                continue
            for k in range(j+codim, n+1):
                ext = sum(w*C[m-j][k-j] for m, w in hist if m >= k)
                if ext:
                    d = k-j-codim
                    t = ext * ((a << (SHIFT*(d+1)))-a)
                    rhs[k] += t if d % 2 else -t
    ans = [0]*(n+1)
    for j in range(dv, n+1):
        a, rem = divmod(rhs[j], B-1)
        assert not rem and a >= 0
        ans[j] = a
        if a:
            for k in range(j+1, n+1):
                d = k-j
                t = C[n-j][d] * ((a << (SHIFT*(d+1)))-a)
                rhs[k] += t if d % 2 else -t
    idx = len(A)
    A.append(tuple(ans))
    dims.append(dv)
    memo[key] = idx
    return idx

@lru_cache(None)
def H(t, delta):
    m = [1]*15
    for v, a in zip((1, 2, 3, 4, 8, 12 ^ delta), t):
        m[v-1] = a
    ns = [sum(m[i] for i in p) for p in points]
    ids = [0]
    for v in range(1, len(V)):
        agg = defaultdict(Counter)
        for w, mids in rel[v]:
            h = agg[ids[w]]
            for u, mu in mids:
                h[ns[u]] += mu
        sig = tuple(sorted((i, tuple(sorted((k, c) for k, c in h.items() if c)))
                           for i, h in agg.items()))
        ids.append(solve_space(dim[v], ns[v], sig))
    n = ns[-1]
    packed = A[ids[-1]][n]
    co = tuple((packed >> (SHIFT*i)) & (B-1) for i in range(n-4))
    assert packed >> (SHIFT*(n-4)) == 0 and co == co[::-1]
    # Independent constant-term check: T_N(0,1) = T_{N*}(1,0).
    assert co[0] == sum(s*prod(m[i] for i in p) for s, p in ind)
    return co

def poly(co):
    return sp.Poly.from_list(list(reversed(co)), x, domain=sp.ZZ)

def variations(s):
    s = [i for i in s if i]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(f):
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        q = seq[-1]
        z = -seq[-2].prem(q if q.LC() > 0 else -q)
        assert not z.is_zero
        seq.append(z.primitive()[1])
    inf = [int(sp.sign(p.LC())) for p in seq]
    return (variations([s*(-1)**p.degree() for s, p in zip(inf, seq)]),
            variations([int(sp.sign(p.TC())) for p in seq]), variations(inf))

@lru_cache(None)
def certify(co):
    f = poly(co)
    sq = [(p.degree(), e, sturm(p)) for p, e in f.sqf_list()[1]]
    good = all(v[0]-v[1] == d for d, e, v in sq)
    if not good:
        return sq, (), None
    d = len(co)-1
    g = []
    for j in range(d//2+1):
        g.append(co[j]-sum(a*comb(d-2*i, j-i) for i, a in enumerate(g)))
    iv = poly(g).intervals(eps=sp.Rational(1, 10**20))
    roots = [(-hi, -lo) for (lo, hi), e in reversed(iv) for _ in range(e)]
    assert len(roots) == len(g)-1 and all(lo > 0 for lo, hi in roots)
    gap = (min(b[0]/a[1] for a, b in zip(roots, roots[1:])),
           min(b[1]/a[0] for a, b in zip(roots, roots[1:])))
    return sq, tuple(g), gap

def enclosure(gap):
    q = 10**9
    return int(sp.floor(q*gap[0])), int(sp.ceiling(q*gap[1])), q

rows = {}
def test(t):
    if t not in rows:
        rec = []
        for delta in (0, 1):
            co = H(t, delta)
            sq, g, gap = certify(co)
            if gap is None:
                print("COUNTEREXAMPLE", t, delta, "ascending H", co,
                      "squarefree factors (degree,multiplicity,V(-inf,0,+inf))", sq,
                      flush=True)
                raise SystemExit
            rec.append((gap, delta, sq, g))
        rows[t] = rec
    return min(rows[t], key=lambda z: sum(z[0]))

def summary(label, ts):
    ts = sorted(set(ts))
    t = min(ts, key=lambda a: sum(test(a)[0]))
    gap, delta, sq, g = test(t)
    degrees = Counter((len(H(a, i))-1, sum(d*(e-1) for d,e,v in rows[a][i][2]))
                      for a in ts for i in (0, 1))
    print(label, "pairs", len(ts), "unequal pairs",
          sum(H(a,0) != H(a,1) for a in ts),
          "distinct H", len({H(a,i) for a in ts for i in (0,1)}),
          "(degree, repeated-degree):counts", sorted(degrees.items()),
          "closest", t, delta, "gamma modulus ratio enclosure", enclosure(gap),
          "sqf/Sturm", sq, flush=True)
    return t

equal = [(a,a,a,b,b,b) for a,b in product(range(1,5), repeat=2)]
for t in equal:
    test(t)
best_equal = summary("a,a,a;b,b,b", equal)
baseline = [(a,a,a,b,b,c) for a,b,c in product(range(1,5), repeat=3)]
for t in baseline:
    test(t)
best_base = summary("a,a,a;b,b,c", baseline)

# Preserve the ground-set size. Allow every ordered transfer of one copy
# between two positions within a triple, on either or both sides.
def splits(t):
    out = {t}
    for i, j in product(range(3), repeat=2):
        if i != j and t[i] >= 2:
            a = list(t)
            a[i] -= 1
            a[j] += 1
            out.add(tuple(a))
    return out

seeds = {best_equal, best_base}
for ts in (equal, baseline):
    ranked = sorted(ts, key=lambda a: sum(test(a)[0]))
    seeds.update(ranked[:2])
near = {a+b for t in seeds for a in splits(t[:3]) for b in splits(t[3:])}
for t in sorted(near):
    test(t)
print("split seeds", sorted(seeds), flush=True)
best = summary("all tested including splits", list(rows))
for t in sorted({(2,2,2,2,2,2), best_equal, best}):
    for gap, delta, sq, g in rows[t]:
        print("EXACT", t, delta, "gamma ascending", g, "sqf/Sturm", sq,
              "ratio enclosure", enclosure(gap), flush=True)
```
