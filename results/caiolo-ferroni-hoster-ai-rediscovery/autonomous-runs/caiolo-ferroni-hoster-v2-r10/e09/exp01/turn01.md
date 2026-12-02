```python
from functools import cache
from itertools import product
from math import comb, gcd
from collections import Counter, defaultdict
from fractions import Fraction

fields = (2, 3, 4, 8, 16, 64, 256)

@cache
def gaussian(q, h, j):
    if j < 0 or j > h:
        return 0
    if j == 0 or j == h:
        return 1
    return gaussian(q, h-1, j-1) + q**j * gaussian(q, h-1, j)

@cache
def spanning(s, h, k):
    n = (s**h - 1) // (s - 1)
    return comb(n, k) - sum(gaussian(s, h, j) * spanning(s, j, k)
                            for j in range(h))

# Type (i,k) with i<a: a rank-i first flat and k second points.
# Type (a,h): the entire first factor and a rank-h second flat.
@cache
def product_lower(q, i, k):
    return tuple(((u, v), gaussian(q, i, u) * comb(k, v))
                 for u in range(i+1) for v in range(k+1)
                 if (u, v) != (i, k))

@cache
def full_lower(a, h, q, s):
    out = [((a, j), gaussian(s, h, j)) for j in range(h)]
    for i in range(a):
        for k in range(a+h-i):
            lo = max(0, k - (a-i) + 1)
            count = sum(gaussian(s, h, j) * spanning(s, j, k)
                        for j in range(lo, min(h, k)+1))
            assert count >= 0
            if count:
                out.append(((i, k), gaussian(q, a, i) * count))
    return tuple(out)

def flags(r, lower):
    f = [0] * (1 << max(0, r-1))
    f[0] = 1
    for rank, mult, subflags in lower:
        if rank:
            bit = 1 << (rank-1)
            for mask, value in enumerate(subflags):
                f[bit + mask] += mult * value
    return tuple(f)

@cache
def product_flags(q, i, k):
    return flags(i+k, ((u+v, m, product_flags(q, u, v))
                       for (u, v), m in product_lower(q, i, k)))

@cache
def full_flags(a, h, q, s):
    return flags(a+h, ((i+k, m, full_flags(a, k, q, s) if i == a
                         else product_flags(q, i, k))
                        for (i, k), m in full_lower(a, h, q, s)))

def gamma(a, b, q, s):
    d = a+b-1
    beta = list(full_flags(a, b, q, s))
    for j in range(d):
        bit = 1 << j
        for start in range(bit, 1 << d, 2*bit):
            for m in range(start, start+bit):
                beta[m] -= beta[m-bit]
    assert min(beta) >= 0
    g = [0] * (1+d//2)
    for S in range(1 << (d-1)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[((1 << d)-1) ^ S]
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    c = gcd(*p)
    return [v//c for v in p]

def sturm(p):
    p = primitive(list(p))
    chain = [p]
    v = primitive([j*p[j] for j in range(1, len(p))])
    while v:
        chain.append(v)
        w = p[:]
        while len(w) >= len(v):
            shift = len(w)-len(v)
            # Pseudo-divide by a positive multiple, preserving Sturm signs.
            c = w[-1] if v[-1] > 0 else -w[-1]
            w = [abs(v[-1])*z for z in w]
            for j, z in enumerate(v):
                w[shift+j] -= c*z
            w = primitive(w)
        p, v = v, [-z for z in w]
    def variations(values):
        signs = [z > 0 for z in values if z]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (variations(p[-1] * (-1)**(len(p)-1) for p in chain),
            variations(p[0] for p in chain),
            variations(p[-1] for p in chain),
            len(chain[-1])-1)

def expand_gamma(g, d):
    return tuple(sum(z*comb(d-2*j, n-j) for j, z in enumerate(g)
                     if j <= n <= d-j) for n in range(d+1))

# Independent of the flag transform: invert zeta, form (chi^rev)^sgn,
# divide each strict interval by x-1, and invert the reduced kernel.
# Columns aggregate over lower flats of a given type under ONE upper flat.
def kernel_H(a, b, q, s):
    top = (a, b)
    def lower(v):
        i, k = v
        return full_lower(a, k, q, s) if i == a else product_lower(q, i, k)
    states = sorted({top} | {u for u, m in lower(top)}, key=lambda v: (sum(v), v))
    idx = {v: j for j, v in enumerate(states)}
    ranks = list(map(sum, states))
    mu = [[0]*len(states) for _ in states]
    H = []
    for v, state in enumerate(states):
        rv = ranks[v]
        mu[v][v] = 1
        if not rv:
            H.append([1])
            continue
        col = [(idx[w], m) for w, m in lower(state)]
        hv = [0]*rv
        for u in range(v):
            gap = rv-ranks[u]
            if not gap:
                continue
            c = [0]*(gap+1)
            for w, m in col:
                if mu[u][w]:
                    c[ranks[w]-ranks[u]] += mu[u][w]*m
            mu[u][v] = -sum(c)
            c[gap] += mu[u][v]
            acc = 0
            for j in range(gap):
                acc -= c[j]
                t = (-1)**gap * acc
                if t:
                    for l, z in enumerate(H[u]):
                        hv[j+l] += t*z
        H.append(hv)
    assert H[-1][0] == (-1)**(a+b)*mu[0][-1]
    return tuple(H[-1])

def eval_negative(g, p):
    n, d = -p.numerator, p.denominator
    v = g[-1]
    power = 1
    for z in g[-2::-1]:
        power *= d
        v = n*v + power*z
    return v

probes = sorted({Fraction(2)**e * Fraction(j, 4)
                 for e in range(-12, 21) for j in range(4, 8)})
common = {}
stats = defaultdict(Counter)
samples = {(2,5,2,2), (5,2,2,2), (2,5,256,2), (5,2,2,256), (6,6,2,2)}
checked = deficits = 0
for a, b, q, s in product(range(2,7), range(2,7), fields, fields):
    r = a+b
    if r < 7:
        continue
    par = (a,b,q,s)
    g = gamma(*par)
    assert g[0] > 0 and g[-1] > 0
    vm, vz, vp, gcddeg = sturm(g)
    stats[r][(len(g)-1, vm, vz, vp, gcddeg)] += 1
    deficit = vm-vz != len(g)-1
    if deficit or par in samples:
        h = kernel_H(*par)
        assert h == expand_gamma(g, r-1), par
        checked += 1
        if par in samples:
            print("sample (a,b,q,s), ascending G, Sturm(-inf,0,+inf), gcd degree:",
                  par, g, (vm,vz,vp), gcddeg, flush=True)
        if deficit:
            import sympy as sp
            x = sp.Symbol("x")
            P = sp.Poly.from_list(list(reversed(h)), gens=x, domain=sp.ZZ)
            Q = P.sqf_part()
            w = sturm([int(z) for z in reversed(Q.all_coeffs())])
            assert w[3] == 0
            print("DEFICIT", par, "ascending H", h, "square-free degree",
                  Q.degree(), "distinct real roots", w[0]-w[2],
                  "negative roots", w[0]-w[1], "variations", w[:3], flush=True)
            deficits += 1
    if r not in common:
        common[r] = [set(probes), set(probes)]
    for sign, pool in enumerate(common[r]):
        pool.difference_update([p for p in pool
                                if (-1)**sign * eval_negative(g, p) <= 0])

assert sum(sum(c.values()) for c in stats.values()) == 931
for r, c in sorted(stats.items()):
    print("rank", r, "histogram (gamma degree,V-,V0,V+,gcd degree):", dict(c))
    k = (r-1)//2
    path = []
    for j in range(1,k):
        choices = sorted(p for p in common[r][j % 2] if not path or p > path[-1])
        if not choices:
            break
        path.append(choices[0])
    if len(path) == k-1:
        print("  shared alternating probes from 0 toward -infinity:",
              [str(-p) for p in path])
print("kernel cross-checks:", checked, "gamma deficits:", deficits)
```
