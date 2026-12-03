```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb, gcd
from sympy import Poly, ZZ, symbols

u = symbols("u")

@cache
def column(b, h):
    return comb(b+h, h), comb(b+h-1, h-1) if h else 0

@cache
def transitions(a, r):
    x, y, z = a
    out = []
    for h in range(min(r, (x+r)//2) + 1):
        for k in range(max(0, r-h-(z+r)//2), min(r-h, (y+r)//2) + 1):
            l = r-h-k
            b = (x+r-2*h, y+r-2*k, z+r-2*l)
            D, O = column(b[0], h)
            E, P = column(b[1], k)
            F, Q = column(b[2], l)
            det = D*E*F - D*P*Q - O*E*Q - O*P*F - 2*O*P*Q
            assert det >= 0
            if det:
                out.append((b, det))
    q = sum(a)
    assert sum(c for _, c in out)*(2*r+q) == q*comb(2*r+q, r)
    return out

@cache
def star(suffix):
    if not suffix:
        return {(1, 2, 0): 1}
    parent = star(suffix[:-1])
    out = defaultdict(int)
    for a, count in parent.items():
        for b, weight in transitions(a, suffix[-1]):
            out[b] += count*weight
    return dict(out)

# The nine extensions of the initial star by a doubleton.
assert star((2,)) == {(3,2,0): 2, (3,0,2): 1, (1,4,0): 1, (1,2,2): 5}

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def primitive(p):
    c = gcd(*p)
    return [v//c for v in p] if c > 1 else p

def negrem(f, g):
    # Negative Euclidean remainder, up to a strictly positive scalar.
    if len(g) == 1:
        return []
    r = f[:]
    while len(r) >= len(g):
        a = abs(g[-1])
        b = r[-1] if g[-1] > 0 else -r[-1]
        h = gcd(a, b)
        a, b = a//h, b//h
        k = len(r)-len(g)
        r = trim([a*v for v in r[:k]] +
                 [a*r[k+j]-b*v for j,v in enumerate(g[:-1])])
    return [-v for v in primitive(r)]

def sturm(f, g):
    f, g = primitive(f), primitive(g)
    seq = [f]
    while g:
        seq.append(g)
        f, g = g, negrem(f, g)
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def minus_inf(seq):
    return variations(p[-1] if len(p)%2 else -p[-1] for p in seq)

def gamma(s):
    d = len(s)-1
    rem, g = s[:], []
    for j in range(d//2+1):
        v = rem[j]
        g.append(v)
        for k in range(d-2*j+1):
            rem[j+k] -= v*comb(d-2*j, k)
    assert not any(rem)
    return trim(g)

def root_certificate(s):
    d = len(s)-1
    g = gamma(s)
    k = next(j for j,v in enumerate(g) if v)
    at_minus_one = d-2*(len(g)-1)
    f = Poly.from_list(g[k:][::-1], u, domain=ZZ)
    real = k+at_minus_one
    distinct = int(k > 0)+int(at_minus_one > 0)
    cert = []
    for factor, mult in f.sqf_list()[1]:
        p = list(map(int, reversed(factor.all_coeffs())))
        seq = sturm(p, [j*p[j] for j in range(1,len(p))])
        left, right = minus_inf(seq), variations(h[0] for h in seq)
        cert.append((len(p)-1, mult, left, right))
        real += 2*mult*(left-right)
        distinct += 2*(left-right)
    actual = max(j for j,v in enumerate(s) if v)
    assert actual == d-k and 0 <= distinct <= real <= actual
    return actual, real, distinct, k, at_minus_one, g, cert

def branch_interlacing(a):
    # Called only after certifying that the sum is real-rooted, so every
    # common factor is real-rooted. The Cauchy index tests alternation
    # of the coprime parts, allowing shared roots in the original pair.
    f, g = trim(a[:]), trim(a[::-1])
    if len(f) < len(g):
        f, g = g, f
    seq = sturm(f, g)
    left = minus_inf(seq)
    right = variations(p[-1] for p in seq)
    gcddeg = len(seq[-1])-1
    ok = len(f)-len(g) <= 1 and abs(left-right) == len(f)-1-gcddeg
    return ok, (len(f)-1, len(g)-1, gcddeg, left, right)

for inventory in [(1,2,4,7,9), (2,4,8,14,18)]:
    N = 2+sum(inventory)
    m, e = divmod(N, 2)
    stats, profiles, inter_fail = Counter(), Counter(), Counter()
    by_d = defaultdict(Counter)
    sextics = set()
    for beta in permutations(inventory):
        p = star(beta)
        assert all(sum(a) == N+1 and tuple(v%2 for v in a) == (1-e,e,e)
                   for a in p)
        profile = []
        for d in range(6,m+1):
            i = m-d
            a = [p.get((2*i+1-e, 2*j+e, 2*(d-j)+e), 0)
                 for j in range(d+1)]
            s = [v+w for v,w in zip(a, reversed(a))]
            if not any(s):
                stats["zero slices"] += 1
                profile.append(None)
                continue
            actual, real, distinct, at0, at1, g, cert = root_certificate(s)
            profile.append((actual,real))
            by_d[d][(actual,real)] += 1
            stats["nonzero slices"] += 1
            stats["actual degree sum"] += actual
            stats["real roots with multiplicity"] += real
            stats["distinct real roots summed over slices"] += distinct
            stats["slices with all roots simple and negative"] += (actual == distinct and not at0)
            if actual != real:
                stats["hits"] += 1
                if stats["hits"] <= 3:
                    print("HIT: word,i,S ascending,Gamma ascending,"
                          "factor (degree,mult,V(-inf),V(0)),degree,real:",
                          (2,)+beta,i,s,g,cert,actual,real,flush=True)
            else:
                ok, icert = branch_interlacing(a)
                stats["weakly interlacing branch pairs"] += ok
                if not ok:
                    inter_fail[d] += 1
                    if sum(inter_fail.values()) == 1:
                        print("First noninterlacing pair: word,i,A ascending,"
                              "(degrees,gcd degree,V(-inf),V(+inf)),sum degree,real:",
                              (2,)+beta,i,a,icert,actual,real,flush=True)
            if d == 6:
                sextics.add(tuple(primitive(s)))
                if beta == inventory or beta == inventory[::-1]:
                    print("Sextic: word,i,Gamma ascending,"
                          "factor (degree,mult,V(-inf),V(0)),mult(-1),mult(0):",
                          (2,)+beta,i,g,cert,at1,at0,flush=True)
        profiles[tuple(profile)] += 1
    print("INVENTORY", inventory, "N", N, "totals", dict(stats))
    print("Order profile frequencies", sorted(profiles.values()),
          "distinct primitive sextics", len(sextics))
    print("formal degree -> {(actual degree,real roots): orders}",
          {d:dict(v) for d,v in by_d.items()})
    print("Noninterlacing branch pairs by formal degree", dict(inter_fail), flush=True)
    star.cache_clear()
    transitions.cache_clear()
```
