```python
from functools import cache
from itertools import product

p = 998244353
leaf = ()

# A child is (marked, subtree). A marked edge contributes
# y - [parent color = child color], so y counts omitted matching edges.
def host(parity, paired_tip):
    children = []
    for w in product((0, 1), repeat=4):
        if sum(w) % 2 != parity:
            continue
        t = ((True, leaf),) if paired_tip else leaf
        for bit in reversed(w):
            if bit == 0:
                t = ((True, leaf), (False, t))
            else:
                t = ((True, ((False, t),)),)
        children.append((False, t))
    return tuple(children)

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, v in enumerate(b):
                c[i+j] += x*v
    return tuple(x % p for x in c)

def interpolate(values):
    # Newton forward interpolation at y = 0,1,...,deg.
    a = [0] * len(values)
    basis = (1,)
    row = values[:]
    for j in range(len(values)):
        for k, b in enumerate(basis):
            a[k] = (a[k] + row[0]*b) % p
        row = [(v-u) % p for u, v in zip(row, row[1:])]
        inv = pow(j+1, -1, p)
        basis = tuple(v*inv % p for v in mul(basis, (-j, 1)))
    for y, v in enumerate(values):
        assert sum(b*pow(y, k, p) for k, b in enumerate(a)) % p == v
    return a

paired = [host(i, True) for i in (0, 1)]
matched = [t + ((True, leaf),) for t in paired]
single = [host(i, False) for i in (0, 1)]
names = ["bare81", "matched82", "host73"] + [f"bouquet{r}" for r in range(1, 5)]
degrees = [40, 41, 32, 64, 64, 64, 64]

for q in (3, 243):
    inv = [0] + [pow((1-pow(q, j, p)) % p, -1, p) for j in range(1, 151)]
    def L(b):
        assert b[0] == 0
        return sum(v*inv[j] for j, v in enumerate(b)) % p

    samples = [[] for _ in names]
    for y in range(max(degrees)+2):
        @cache
        def B(t):
            a = (0, 1)
            for marked, u in t:
                b = B(u)
                a = mul(a, (((y if marked else 1)*L(b)) % p,) +
                        tuple(-v for v in b[1:]))
            return a

        diffs = [(L(B(e))-L(B(o))) % p for e, o in (paired, matched, single)]
        e, o = map(B, single)
        se, so = L(e), L(o)
        for r in range(1, 5):
            e, o = (mul(v, (inv[1], -1)) for v in (e, o))
            diffs.append((L(e)*so-se*L(o)) % p)
        for row, d in zip(samples, diffs):
            row.append(d)
        B.cache_clear()

    print("q =", q)
    for name, deg, row in zip(names, degrees, samples):
        a = interpolate(row[:deg+1])
        assert all(sum(b*pow(y, k, p) for k, b in enumerate(a)) % p == row[y]
                   for y in range(deg+1, len(row)))
        nz = [k for k, v in enumerate(a) if v]
        print(name, "first nonzero omission layer", (nz[0], a[nz[0]]) if nz else None,
              "last", nz[-1] if nz else None, "nonzero layers", len(nz),
              "full difference", sum(a) % p)
```
