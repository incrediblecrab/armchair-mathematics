```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
from math import gcd, comb, prod
from fractions import Fraction

@cache
def gaussian(n, j, q):
    if j == 0 or j == n:
        return 1
    return gaussian(n-1, j-1, q) + q**j * gaussian(n-1, j, q)

def add_product(out, n, f, g):
    if len(f) > len(g):
        f, g = g, f
    for i, v in enumerate(f):
        w = n*v
        for j, u in enumerate(g):
            out[i+j] += w*u

def solver(qs):
    blocks = [tuple(i for i, v in enumerate(qs) if v == q) for q in sorted(set(qs))]

    @cache
    def canon(a):
        b = list(a)
        for block in blocks:
            for i, v in zip(block, sorted(a[i] for i in block)):
                b[i] = v
        return tuple(b)

    @cache
    def solve(k, a):
        # Entries: mu, reduced twisted kernel, H*, first undeleted, then deleted.
        r = k + sum(a)
        if not r:
            return (1, (), (1,)), (1, (), (1,))
        distinct = k > 0 and any(a)
        c = [1] + [0]*(r-1)
        h = [0]*r
        if distinct:
            cd, hd = c.copy(), h.copy()
        for b in product(*(range(v+1) for v in a)):
            s = sum(b)
            gb = prod(gaussian(v, u, q) for v, u, q in zip(a, b, qs))
            lift = prod(q**u for q, u in zip(qs, b))
            lo = canon(b)
            hi = canon(tuple(v-u for v, u in zip(a, b)))
            for t in range(k+1):
                d = t+s
                if not 0 < d < r:
                    continue
                n = gb * gaussian(k, t, qs[0]) * lift**(k-t)
                orig, deleted = solve(t, lo)
                upper_h = solve(k-t, hi)[0][2]
                c[d] += n*orig[0]
                add_product(h, n, orig[1], upper_h)
                if distinct and s:
                    cd[d] += n*deleted[0]
                    add_product(hd, n, deleted[1], upper_h)

        def finish(c, h):
            # c contains ranks 0,...,r-1 of chi^rev; mu supplies rank r.
            mu = -sum(c)
            sign = (-1)**(r+1)
            p, K = 0, []
            for v in c:
                p += v
                K.append(sign*p)
            H = tuple(u+v for u, v in zip(h, K))
            assert H == H[::-1] and H[0] == (-1)**r*mu > 0
            return mu, tuple(K), H

        orig = finish(c, h)
        deleted = finish(cd, hd) if distinct else (None if k else orig)
        return orig, deleted

    return solve

def gamma(H):
    L = len(H)-1
    f = list(H)
    g = []
    for j in range(L//2+1):
        v = f[j]
        g.append(v)
        for i in range(L-2*j+1):
            f[i+j] -= v*comb(L-2*j, i)
    assert not any(f)
    while len(g) > 1 and not g[-1]:
        g.pop()
    return tuple(g)

def primitive(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v//g for v in a]

def chain(p):
    seq = [primitive(p)]
    b = primitive([i*p[i] for i in range(1, len(p))])
    while b:
        a = seq[-1][:]
        seq.append(b)
        while len(a) >= len(b):
            shift = len(a)-len(b)
            g = gcd(a[-1], b[-1])
            m = abs(b[-1])//g
            n = (a[-1]//g)*(1 if b[-1] > 0 else -1)
            a = [m*v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= n*v
            a = primitive(a)
        b = [-v for v in a]
    return seq

def sturm(p):
    p = list(p)
    zeros = 0
    while p and not p[0]:
        zeros += 1
        p.pop(0)
    assert p
    p = primitive(p)
    seq = chain(p)
    g = seq[-1]
    gcd_degree = len(g)-1
    if gcd_degree:
        a = p[:]
        q = [0]*(len(p)-len(g)+1)
        for j in reversed(range(len(q))):
            q[j], rem = divmod(a[j+len(g)-1], g[-1])
            assert rem == 0
            for i, v in enumerate(g):
                a[i+j] -= q[j]*v
        assert not any(a)
        seq = chain(q)
        assert len(seq[-1]) == 1
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm = variations([f[-1]*(-1)**(len(f)-1) for f in seq])
    vz = variations([f[0] for f in seq])
    return zeros, gcd_degree, len(seq[0])-1, vm, vz

assert sturm((4, 4, 1)) == (0, 1, 1, 1, 0)
assert sturm((1, 0, 1))[3:] == (1, 1)
assert solver((2, 2))(1, (1, 1))[1][2] == (3, 11, 3)

counts = Counter()
profiles = defaultdict(set)
best_ratio = {}
comparison = Counter()
hit = None

def test(k, a, qs, solve):
    global hit
    key = (k+sum(a), k, len(a), qs, a)
    orig, deleted = solve(k, a)
    ratios = []
    for name, result in (("deleted", deleted), ("control", orig)):
        H = result[2]
        G = gamma(H)
        zero, gd, deg, vm, vz = sturm(G)
        counts[key[0], len(a), name] += 1
        profiles[key[0], name].add((zero, gd, deg, vm, vz))
        if vm-vz != deg:
            record = (key, name, H, G, (zero, gd, deg, vm, vz), sturm(H))
            if hit is None or record[:2] < hit[:2]:
                hit = record
        if key[0] == 5:
            A, B, C = G
            v = Fraction(B*B, 4*A*C)
            ratios.append(v)
            record = (v, key, H, G, (vm, vz))
            if name not in best_ratio or record < best_ratio[name]:
                best_ratio[name] = record
    if ratios:
        comparison[(ratios[0] > ratios[1])-(ratios[0] < ratios[1])] += 1
    if key == (5, 1, 2, (2, 256), (3, 1)):
        print("mixed rank-5 example: (mu, K, H), endpoint data on H",
              [(s, sturm(s[2])) for s in (deleted, orig)], flush=True)

for m in (2, 3):
    fields = sorted(set(combinations_with_replacement((2, 4, 16, 256), m)) | {(3,)*m})
    for qs in fields:
        solve = solver(qs)
        ks = (1, 2, 3) if len(set(qs)) == 1 and qs[0] in (2, 3, 4) else (1,)
        for k in ks:
            todo = set()
            def compositions(n, length):
                if length == 1:
                    if n >= 1:
                        yield (n,)
                    return
                for v in range(1, n-length+2):
                    for tail in compositions(n-v, length-1):
                        yield (v,)+tail
            for r in range(5, 13):
                todo.update(compositions(r-k, m))
            if qs in ((2, 256), (2, 4, 256), (2,)*m, (3,)*m, (4,)*m):
                for r in range(13, 25):
                    for j in range(m):
                        a = [1]*m
                        a[j] = r-k-m+1
                        todo.add(tuple(a))
            for a in sorted(todo, key=lambda a: (sum(a), a)):
                if any(qs[i] == qs[i+1] and a[i] > a[i+1] for i in range(m-1)):
                    continue
                test(k, a, qs, solve)
        solve.cache_clear()
    print("finished branch count", m, "deleted parameter tuples",
          sum(v for (r, h, name), v in counts.items() if h == m and name == "deleted"),
          "smallest deficit so far", hit, flush=True)

print("rank: (# two-branch, # three-branch); squarefree Sturm profiles "
      "(zero multiplicity, derivative-gcd degree after stripping zero, squarefree degree, V(-inf), V(0))")
for r in range(5, 25):
    print(r, (counts[r, 2, "deleted"], counts[r, 3, "deleted"]),
          "deleted", sorted(profiles[r, "deleted"]), "control", sorted(profiles[r, "control"]))
print("rank-5 minimum B^2/(4AC) by model:", best_ratio)
print("rank-5 deletion/control ratio comparisons (-1 below, 0 equal, +1 above):", dict(comparison))
print("smallest deficit:", hit)
```
