```python
from collections import Counter
from functools import cache
from itertools import product, accumulate
from math import comb, prod
import sympy as sp

x = sp.Symbol("x")

@cache
def path_flats(C, contracted):
    counts = Counter()
    for v in product(*(range(L + 1) for L in C)):
        intact = tuple(L for L, j in zip(C, v) if j == L)
        if (contracted or intact) and any(j == L - 1 for L, j in zip(C, v)):
            continue
        loose = sum(v) - sum(intact)
        n = prod(comb(L, j) for L, j in zip(C, v))
        # In a restriction, every selected edge of an incomplete path is a coloop.
        if not contracted and len(intact) == 1:
            loose += intact[0]
            intact = ()
        counts[loose, intact] += n
    return counts

def rank(k, C, contracted):
    return k + sum(C) - (len(C) if contracted else max(0, len(C) - 1))

@cache
def chow(k, C, contracted):
    r = rank(k, C, contracted)
    if r == 0:
        return (1,), (1,)
    by_gap = [[0] * (r - d + 1) for d in range(r + 1)]
    top_count = 0
    for (loose, intact), n in path_flats(C, contracted).items():
        for j in range(k + 1):
            d = r - rank(loose + j, intact, contracted)
            m = n * comb(k, j)
            if d == 0:
                top_count += m
                continue
            F, _ = chow(loose + j, intact, contracted)
            row = by_gap[d]
            for i, z in enumerate(F):
                row[i] += m * z
    assert top_count == 1

    # Prop. 4.6: multiply each signed row by 1+x+...+x^d via differences.
    diff = [0] * (r + 2)
    for d in range(1, r + 1):
        for i, z in enumerate(by_gap[d]):
            t = z if d % 2 else -z
            diff[i] += t
            diff[i + d + 1] -= t
    F = tuple(accumulate(diff))[:-1]
    H = list(F)
    xH = list(F)
    for d in range(1, r + 1):
        for i, z in enumerate(by_gap[d]):
            t = -z if d % 2 else z
            H[i + d] += t
            xH[i] += t
    assert H[-1] == 0 and xH == [0] + H[:-1]  # both forms of Prop. 4.7
    H = tuple(H[:-1])
    assert H == H[::-1] and min(H) > 0
    return F, H

def poly(h):
    return sp.Poly.from_list(h[::-1], gens=x, domain=sp.ZZ)

def variations(s):
    v = [a for a in s if a]
    return sum(a != b for a, b in zip(v, v[1:]))

def sturm(p):
    q = p.sqf_part().primitive()[1]
    chain = [q, q.diff().primitive()[1]]
    while chain[-1].degree() > 0:
        a, b = chain[-2:]
        rem = a.prem(b)
        assert not rem.is_zero
        exponent = a.degree() - b.degree() + 1
        if b.LC() > 0 or exponent % 2 == 0:
            rem = -rem
        chain.append(rem.primitive()[1])
    vm = variations([sp.sign(f.LC()) * (-1)**f.degree() for f in chain])
    vz = variations([sp.sign(f.TC()) for f in chain])
    vp = variations([sp.sign(f.LC()) for f in chain])
    assert p.TC() != 0
    return (p.degree(), q.degree(), vm, vz, vp)

stats, first_bad, samples = {}, {}, []
common = Counter()
for twos in (1, 2):
    for a in range(3, 7):
        for b in range(a, 13):
            L = (2,) * twos + (a, b)
            G, D, K = [poly(chow(0, C, ct)[1]) for C, ct in
                       [((1,) + L, False), (L, False), (L, True)]]
            B = sp.Poly(x + 1, x) * K
            assert G.TC() == prod(L) and K.TC() == prod(j - 1 for j in L)
            assert G.TC() == D.TC() + K.TC()
            cases = [('graph', G), ('delete', D), ('contract', K),
                     ('lambda=1/4 (scaled by 4)', 4*D + B),
                     ('lambda=1', D + B), ('lambda=4', D + 4*B)]
            certs = {}
            for name, p in cases:
                deg, sf, vm, vz, vp = certs[name] = sturm(p)
                neg, pos, nonreal = vm-vz, vz-vp, sf-(vm-vp)
                s = stats.setdefault((twos, name), Counter())
                s['tested'] += 1
                s['only_negative'] += int(neg == sf)
                s['simple'] += int(deg == sf)
                s['distinct_negative_total'] += neg
                if pos or nonreal:
                    first_bad.setdefault(name, ((1,) + L, p.all_coeffs()[::-1],
                                                certs[name], pos, nonreal))
            if a == b == 3:
                samples.append(((1,) + L, [(name, p.all_coeffs()[::-1], certs[name])
                                           for name, p in cases[:3]]))

            # A common interlacer can put its i-th root in the intersection
            # of the two closed i-th root gaps. Check all gaps by exact isolation.
            roots = sp.polys.polytools.intervals([D.as_expr(), B.as_expr()])
            orders = [[], []]
            for idx, (_, multiplicities) in enumerate(roots):
                for which, m in multiplicities.items():
                    orders[which].extend([idx] * m)
            u, v = orders
            ok = (len(u) == len(v) == D.degree() and
                  all(max(u[i], v[i]) <= min(u[i+1], v[i+1])
                      for i in range(len(u) - 1)))
            common[twos, ok] += 1
    print("finished family:", twos, "length-two paths", flush=True)

print("Sample coefficients ascending; certificate=(degree,sqf_degree,V(-inf),V(0),V(+inf))")
for sample in samples:
    print(sample)
for key, s in stats.items():
    print(key, dict(s))
print("common interlacer counts (twos,exists):", dict(common))
print("first failures by category:", first_bad)
```
