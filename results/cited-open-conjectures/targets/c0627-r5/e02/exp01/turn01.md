```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import comb
from random import Random

@lru_cache(None)
def basis_change(q, a, b):
    ax, ay = divmod(a, q)
    bx, by = divmod(b, q)
    det = (ax*by - ay*bx) % q
    if not det:
        return None
    d = pow(det, -1, q)
    return tuple(((by*x-bx*y)*d % q)*q + ((ax*y-ay*x)*d % q)
                 for x, y in product(range(q), repeat=2))

def canonical(q, forms):
    nz = set(forms) - {0}
    return min(tuple(sorted(t[f] for f in forms))
               for a in nz for b in nz
               if (t := basis_change(q, a, b)) is not None)

def kernels(q, r, exhaustive):
    n = r + 2
    if exhaustive:
        # Any rank-two generator can normalize two of its columns to this pair.
        return {canonical(q, (q, 1) + rest)
                for rest in combinations_with_replacement(range(q*q), n-2)}
    rng = Random(107231*q+r)
    out = set()
    for mode in range(4):
        for _ in range(20):
            forms = [q, 1]
            directions = list(range(1, q))
            rng.shuffle(directions)
            for i in range(n-2):
                if mode == 0:
                    f = rng.choice((0, q, 1))
                elif mode == 1:
                    f = rng.randrange(q) * rng.choice((1, q))
                elif mode == 2:
                    a = rng.randrange(1, q)
                    f = a*q + a*directions[i % len(directions)] % q
                else:
                    f = rng.randrange(q*q)
                forms.append(f)
            out.add(canonical(q, tuple(forms)))
    return out

def confirm(q, r, forms, deficits):
    n = len(forms)
    i, j = forms.index(q), forms.index(1)
    other = [h for h in range(n) if h not in (i, j)]
    V = []
    for h in other:
        a, b = divmod(forms[h], q)
        row = [0]*n
        row[h], row[i], row[j] = 1, -a % q, -b % q
        V.append(row)
    caps = [(r-1)*q-1-deficits[0]] + [q-1-e for e in deficits[1:]]
    assert sum(caps) == 2*r*q-r
    N = 0
    for u in range(caps[i+1]+1):
        for v in range(caps[j+1]+1):
            x = [0]*n
            x[i], x[j] = u, v
            for row, h in zip(V, other):
                x[h] = (-row[i]*u-row[j]*v) % q
            if any(z > c for z, c in zip(x, caps[1:])):
                continue
            z = r*q-sum(x)
            if 0 <= z <= caps[0]:
                ways = comb(caps[0], z)
                for c, m in zip(caps[1:], x):
                    ways *= comb(c, m)
                N += ways
    assert N == 0, ("cover disagrees with indexed count", N)
    print("HIT", q, r, "nonzero type matrix rows", V,
          "multiplicities (zero first)", caps, "indexed count", N, flush=True)
    raise SystemExit

def test_kernel(q, r, forms):
    n, B = r+2, q-3
    coords = [divmod(f, q) for f in forms]
    profiles = [tuple((a*u+b*v) % q for a, b in coords)
                for u, v in product(range(q), repeat=2)]
    heights = list(map(sum, profiles))
    for x, h in zip(profiles, heights):
        w = n-x.count(0)
        if w == 1 or (w == 2 and h == q):
            return None  # Quotient columns include zero or two equal types.
    allbits = (1 << (q*q))-1
    caps = []
    for i in range(n):
        by_value = [0]*q
        for t, x in enumerate(profiles):
            by_value[x[i]] |= 1 << t
        masks = [allbits]
        for e in range(1, B+1):
            masks.append(masks[-1] & ~by_value[q-e])
        caps.append(masks)
    ds = [0]*n
    def scan(i, left, alive):
        if not left:
            out = alive.bit_count()
            if not out:
                confirm(q, r, forms, [e0]+ds[:i]+[0]*(n-i))
            return out
        if i == n-1:
            out = (alive & caps[i][left]).bit_count()
            if not out:
                confirm(q, r, forms, [e0]+ds[:i]+[left])
            return out
        best = q*q
        for d in range(left+1):
            ds[i] = d
            best = min(best, scan(i+1, left-d, alive & caps[i][d]))
        return best
    best = q*q
    for e0 in range(B+1):
        eligible = sum(1 << t for t, h in enumerate(heights)
                       if q+1+e0 <= h <= r*q)
        best = min(best, scan(0, B-e0, eligible))
    return best

print("q r scope proper_kernel_classes kernel_deficit_pairs min_surviving_profiles", flush=True)
for q in (5, 7, 11):
    for r in range(4, 9):
        if r == q:
            continue
        exhaustive = r == 4 and q in (5, 7)
        tested, minimum = 0, q*q
        for forms in kernels(q, r, exhaustive):
            m = test_kernel(q, r, forms)
            if m is not None:
                tested += 1
                minimum = min(minimum, m)
        print(q, r, "all" if exhaustive else "sample", tested,
              tested*comb(q-3+r+2, r+2), minimum, flush=True)
```
