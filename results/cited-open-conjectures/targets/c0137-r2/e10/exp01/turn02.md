```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import numpy as np
import sympy as s

x = s.symbols("x")

def bounded_indices(B):
    out = {}
    def visit(n, D, h, start):
        assert n not in out
        out[n] = D
        for p in s.primerange(start, 2*(B//h)+2):
            u, v, w = n*p, D*(p-1), h*((p-1)//2)
            while w <= B:
                visit(u, v, w, p+1)
                u, v, w = u*p, v*p, w*p
    visit(1, 1, 2, 3)
    t = 1
    while t <= B:
        visit(2*t, t, t, 3)
        t *= 2
    del out[1]
    return out

@lru_cache(None)
def phi(n):
    return s.cyclotomic_poly(n, x, polys=True).set_domain(s.ZZ)

@lru_cache(None)
def endpoints(n):
    F = s.factorint(n)
    a = next(iter(F)) if len(F) == 1 else 1
    b = 1
    if n % 2 == 0:
        if len(F) == 1:
            b = 2
        elif len(F) == 2 and F[2] == 1:
            b = next(p for p in F if p != 2)
    return int(a), int(b)

def sqdiv(n):
    return [j for j in range(1, isqrt(n)+1) if n % (j*j) == 0]

def inside_two(f):
    # Schur recursion for f(2x), descending coefficients.
    a = [v << (len(f)-1-i) for i, v in enumerate(f)]
    while len(a) > 1:
        u, v = a[0], a[-1]
        if abs(v) >= u:
            return False
        a = [u*a[i]-v*a[~i] for i in range(len(a)-1)]
    return True

def candidates(d, c, u, v):
    even = (u+v)//2-1-c
    odd = (u-v)//2
    if d == 4:
        raw = ((1,A,even,odd-A,c) for A in range(-8,9))
    else:
        # For pair radii r,s,t, the log-radius polytope has vertices
        # permuting (log 2, -log 2, log(sqrt(c))). Bounds on |A|,|E|,|B|
        # are maxima of convex exponential sums there: 2 sum r,
        # 2c sum 1/r, and sum r^2 + 4 sum_{i<j} r_i*r_j.
        ab, eb, bb = (7,7,20) if c == 1 else (8,13,25)
        raw = ((1,A,B,odd-A-E,even-B,E,c)
               for A in range(-ab,ab+1) for E in range(-eb,eb+1)
               for B in range(-bb,bb+1))
    out = []
    for f in raw:
        if f == f[::-1] or not inside_two(f) or not inside_two(f[::-1]):
            continue
        F = s.Poly.from_list(f, x, domain=s.ZZ)
        if F.count_roots(-s.oo, s.oo) == 0 and F.is_irreducible:
            assert F.eval(1) == u and F.eval(-1) == v
            out.append((f,F))
    return out

@lru_cache(None)
def split_evaluation(j, d):
    # In a splitting field F_p with p = 1 mod j, the product over
    # primitive j-th roots computes the exact resultant modulo p.
    p = ((100000+j-1)//j)*j + 1
    while not s.isprime(p):
        p += j
    w = pow(int(s.primitive_root(p)), (p-1)//j, p)
    assert pow(w,j,p) == 1 and all(pow(w,j//q,p) != 1 for q in s.factorint(j))
    y = np.array([pow(w,i,p) for i in range(1,j) if gcd(i,j) == 1],
                 dtype=np.int64)
    powers = [np.ones_like(y)]
    for _ in range(d):
        powers.append((powers[-1]*y) % p)
    assert p < 2**30
    return p, np.stack(powers[::-1])

def norm_mod(matrix, powers, p):
    a = (matrix @ powers) % p
    while a.shape[1] > 1:
        end = a.shape[1] & ~1
        z = (a[:,:end:2]*a[:,1:end:2]) % p
        a = z if end == a.shape[1] else np.concatenate((z,a[:,-1:]), axis=1)
    return a[:,0]

for d,c,B in [(4,1,57), (6,1,116), (6,2,54)]:
    inds = bounded_indices(B)
    groups = defaultdict(list)
    for n,D in inds.items():
        if D >= 2*d:
            groups[D].append(n)
    patterns = defaultdict(set)
    for ns in groups.values():
        for n,m in combinations(sorted(ns),2):
            a,b = endpoints(n)
            e,h = endpoints(m)
            for u in sqdiv(a+e):
                for v in sqdiv(b+h):
                    if (u-v) % 2 == 0:
                        patterns[u,v].add((n,m))
    stats = Counter()
    by_degree = Counter()
    hits = []
    max_unit_j = max_unit_D = 0
    for (u,v), pairs in sorted(patterns.items()):
        fs = candidates(d,c,u,v)
        stats["endpoint_patterns"] += 1
        stats["eligible_f"] += len(fs)
        if not fs:
            continue
        js = sorted({n for pair in pairs for n in pair})
        stats["f_index_tests"] += len(fs)*len(js)
        units = defaultdict(dict)
        for j in js:
            p, powers = split_evaluation(j,d)
            assert powers.shape[1] == inds[j]
            for offset in range(0,len(fs),128):
                sub = fs[offset:offset+128]
                a = np.array([f for f,F in sub], dtype=np.int64)
                z = norm_mod(a,powers,p)
                # F has only conjugate pairs and is noncyclotomic, so its
                # integer resultant is strictly positive, not merely nonzero.
                for local in np.flatnonzero(z == 1):
                    i = offset + int(local)
                    f,F = fs[i]
                    rem = phi(j).rem(F)
                    R = int(F.resultant(rem))
                    assert R > 0 and R % p == 1
                    stats["passed_modular_norm"] += 1
                    if R != 1:
                        continue
                    stats["exact_unit_remainders"] += 1
                    max_unit_j = max(max_unit_j,j)
                    max_unit_D = max(max_unit_D,inds[j])
                    by_degree[inds[j]] += 1
                    units[i,inds[j]][j] = rem
        for (i,D), rems in units.items():
            f,F = fs[i]
            for n,m in combinations(sorted(rems),2):
                if (n,m) not in pairs:
                    continue
                stats["compatible_equal_totient_unit_pairs"] += 1
                if rems[n] != -rems[m]:
                    continue
                G = s.Poly.from_list(f[::-1],x,domain=s.ZZ)
                S = phi(n)+phi(m)
                Q = S.exquo(F*G)
                assert F != G and F*G*Q == S
                hits.append((n,m,F.as_expr(),G.as_expr(),Q.as_expr()))
    print("class", (d,c), "h <=", B, dict(stats),
          "unit totient histogram", sorted(by_degree.items()),
          "max unit index,totient", (max_unit_j,max_unit_D),
          "certified hits", hits, flush=True)
```
