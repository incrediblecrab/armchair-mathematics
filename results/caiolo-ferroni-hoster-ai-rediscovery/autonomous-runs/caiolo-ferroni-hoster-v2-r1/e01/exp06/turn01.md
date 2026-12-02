```python
from itertools import product, permutations
from functools import cache
from sympy import ZZ
from sympy.polys.rings import ring

def discriminant(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def experiment(dims, delete_p, truncate):
    n = len(dims)
    R, *z = ring(",".join(f"z{i}" for i in range(n)), ZZ)
    q = [v + 2 for v in z]
    one, zero = R.one, R.zero
    origin = (0,)*n

    @cache
    def gaussian(i, u, v):
        if v == 0 or v == u:
            return one
        return gaussian(i, u-1, v-1) + q[i]**v * gaussian(i, u-1, v)

    top = (1,) + tuple(d-1 for d in dims)
    p = (1,) + origin
    r = sum(top) - int(truncate)
    proper = sorted((s for s in product(range(2), *(range(d) for d in dims))
                     if 0 < sum(s) < r and not (delete_p and s == p)), key=sum)

    # flags[F][mask] counts chains strictly between the bottom and a fixed F.
    flags = {}
    for F in proper + [top]:
        row = {0: one}
        for B, subrow in flags.items():
            if any(b > f for b, f in zip(B, F)):
                continue
            count = one
            for i, (u, v) in enumerate(zip(F[1:], B[1:])):
                count *= gaussian(i, u, v) * q[i]**((F[0]-B[0])*v)
            bit = 1 << (sum(B)-1)
            for mask, a in subrow.items():
                key = mask | bit
                row[key] = row.get(key, zero) + count*a
        flags[F] = row

    full = (1 << (r-1))-1
    h = [flags[top].get(mask, zero) for mask in range(full+1)]
    for i in range(r-1):
        for mask in range(full+1):
            if mask & (1 << i):
                h[mask] = h[mask] - h[mask ^ (1 << i)]
    g = [zero for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            j = S.bit_count()
            g[j] = g[j] + h[full ^ S]  # Theorem 4.9
    D = discriminant(g)

    print("\nlocal ranks", dims, "delete p", delete_p, "truncated", truncate)
    g2 = tuple(a.get(origin, 0) for a in g)
    print("G ascending at all q=2:", g2, "Delta:", discriminant(g2))
    print("G coefficientwise nonnegative in q_i-2:",
          all(c >= 0 for a in g for c in a.values()))

    def stats(D):
        return (len(D), sum(c < 0 for c in D.values()),
                min(D.values(), default=0), D.get(origin, 0))

    print("Delta in q_i-2 (support, negatives, minimum nonzero coefficient, constant):",
          stats(D))
    if D.get(origin, 0) > 0 and all(c >= 0 for c in D.values()):
        print("Exact certificate: Delta > 0 on the entire orthant q_i >= 2.")
        return

    # An orthant with mixed coefficients can still have a positive-coefficient
    # certificate in successive differences of the ordered field sizes.
    unresolved = []
    for order in permutations(range(n)):
        subs = [zero]*n
        t = zero
        for k, i in enumerate(order):
            t = t + z[k]
            subs[i] = t
        powers = [[one] for _ in range(n)]
        for i in range(n):
            for _ in range(max((m[i] for m in D), default=0)):
                powers[i].append(powers[i][-1]*subs[i])
        E = zero
        for m, c in D.items():
            t = R(c)
            for i, k in enumerate(m):
                t = t*powers[i][k]
            E = E+t
        print("ascending order", order, "Delta statistics:", stats(E))
        if E.get(origin, 0) <= 0 or any(c < 0 for c in E.values()):
            unresolved.append(order)
    if not unresolved:
        print("Exact certificate: Delta > 0 in every ordering chamber.")
        return

    def evaluate(a, qs):
        result = 0
        for m, c in a.items():
            for v, k in zip(qs, m):
                c *= (v-2)**k
            result += c
        return result

    fields = (2,3,4,5,7,8,9,13,16,25,64,127,256,1024,65537)
    tested = 0
    for qs in product(fields, repeat=n):
        if tuple(sorted(range(n), key=qs.__getitem__)) not in unresolved:
            continue
        gg = tuple(evaluate(a, qs) for a in g)
        dd = discriminant(gg)
        tested += 1
        if dd < 0:
            print("WITNESS: fields", qs, "gamma", gg, "discriminant", dd)
            return
    print("No negative discriminant in", tested, "grid points in unresolved chambers.")

for args in [((3,4), True, False), ((4,4), True, False),
             ((3,3,3), False, True)]:
    experiment(*args)
```
