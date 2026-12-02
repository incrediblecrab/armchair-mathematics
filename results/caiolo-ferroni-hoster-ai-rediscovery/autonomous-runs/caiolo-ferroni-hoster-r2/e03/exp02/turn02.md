```python
from functools import cache
from itertools import product
from math import comb, prod

def test_pencils(p, cuts, expected_base):
    r = sum(p)
    d = (r - 1) // 2
    cap = tuple(p[i] + p[(i+1) % 4] for i in range(4))
    zero = (0, 0, 0, 0)

    # Full Hall minimum, including opposite pairs and triples.
    hall = []
    for mask in range(16):
        slots = {j for i in range(4) if mask >> i & 1
                 for j in (i, (i+1) % 4)}
        hall.append((sum(p[j] for j in slots),
                     tuple(i for i in range(4) if not (mask >> i & 1))))

    @cache
    def rank(b):
        return min(k + sum(b[i] for i in outside) for k, outside in hall)

    flats = {}
    for b in product(*(range(v+1) for v in cap)):
        k = rank(b)
        if all(rank(b[:i] + (b[i]+1,) + b[i+1:]) > k
               for i in range(4) if b[i] < cap[i]):
            flats[b] = k
    lower = {b: [(c, flats[c]) for c in product(*(range(v+1) for v in b))
                 if c != b and c in flats] for b in flats}

    @cache
    def incidence(b):
        if b == zero:
            return (1,)
        label = tuple(min(v, h) for v, h in zip(b, cap))
        k = flats[label]
        top = label == cap
        rows = [[0]*(t+1) for t in range(k)]
        for c, t in lower[label]:
            a = tuple(b[i] if c[i] == cap[i] else c[i] for i in range(4))
            mult = prod(comb(v, u) for v, u in zip(b, a))
            row = rows[t]
            for j, z in enumerate(incidence(a)):
                row[j] += mult*z
        out = [0]*(k+1-top)
        for t, row in enumerate(rows):
            e = k-t
            for j, z in enumerate(row):
                z = z if e % 2 else -z
                for h in range(e+1-top):
                    out[j+h] += z
        return tuple(out)

    @cache
    def gamma(m):
        h = list(incidence(tuple(a+b for a,b in zip(cap,m))))
        g = []
        for j in range(d+1):
            z = h[j]
            g.append(z)
            for k in range(r-2*j):
                h[j+k] -= z*comb(r-1-2*j,k)
        assert not any(h)
        return tuple(g)

    assert gamma(zero) == expected_base
    # In a chain, the last partial count u of type i contributes binom(n_i,u)
    # on entering saturation. All other factors for that type are constant.
    # Thus degree in m_i=n_i-cap_i is <= cap_i-1, even for arbitrarily large m_i.
    # With at most two nonzero m_i, only Newton indices of support <= 2 contribute.
    C = {}
    for a in product(*(range(h) for h in cap)):
        if sum(v != 0 for v in a) > 2:
            continue
        row = [0]*(d+1)
        for b in product(*(range(v+1) for v in a)):
            w = (-1)**(sum(a)-sum(b)) * prod(comb(v,u) for v,u in zip(a,b))
            for j, z in enumerate(gamma(b)):
                row[j] += w*z
        C[a] = tuple(row)

    checked = 0
    for m in product((0,3,31), repeat=4):
        if sum(v != 0 for v in m) <= 2:
            recon = [0]*(d+1)
            for a, g in C.items():
                w = prod(comb(v,u) for v,u in zip(m,a))
                for j, z in enumerate(g):
                    recon[j] += w*z
            assert tuple(recon) == gamma(m)
            checked += 1

    def oriented(g):
        vals = [g[-1]]
        for j, (u,v) in enumerate(cuts,1):
            vals.append((-1)**(d-j) * sum(z*u**k*v**(d-k) for k,z in enumerate(g)))
        return tuple(vals + [g[0]])

    active = {a: oriented(g) for a,g in C.items() if any(g)}
    mins = tuple(map(min, zip(*active.values())))
    print("slots", p, "checked grid", checked, "Newton rows", len(C),
          "nonzero rows", len(active), "separators", cuts, flush=True)
    print("minima over nonzero Newton rows (leading, oriented cuts, constant)", mins,
          "base", active[zero], flush=True)
    if min(mins) >= 0 and min(active[zero]) > 0:
        print("CERTIFIED: same separators for every nonnegative integer enlargement"
              " of at most two types", flush=True)
    else:
        for i in range(4):
            for j in range(i+1,4):
                rows = {a:v for a,v in active.items()
                        if all(a[k] == 0 for k in range(4) if k not in (i,j))}
                print("pair", (i+1,j+1), "minima", tuple(map(min,zip(*rows.values()))))
        for j,z in enumerate(mins):
            if z < 0:
                a = next(a for a,v in active.items() if v[j] == z)
                print("failed coefficient test only: index", a, "gamma row", C[a],
                      "test column", j, "value", z)

test_pencils((1,2,3,3), ((-1,1),(-1,3),(-1,16)),
             (23588,7546548,130720446,301528686,56405300))
test_pencils((1,3,2,5), ((-1,1),(-1,2),(-1,8),(-1,43)),
             (310441,401599687,19800919517,150451346123,207552277488,26862232938))
```
