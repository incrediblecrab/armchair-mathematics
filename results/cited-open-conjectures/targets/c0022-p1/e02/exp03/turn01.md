```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, prod

def partitions(n, top):
    if n == 0:
        yield ()
    for a in range(min(n, top), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def z(mu):
    return prod(a**k * factorial(k) for a, k in Counter(mu).items())

@cache
def ordinary(beta, mu):
    if not mu:
        return 1
    r, *tail = mu
    ans = 0
    for b in beta:
        c = b-r
        if c >= 0 and c not in beta:
            nxt = tuple(sorted((set(beta)-{b}) | {c}, reverse=True))
            ans += (-1)**sum(c < x < b for x in beta) * ordinary(nxt, tuple(tail))
    return ans

@cache
def splits(mu):
    items = tuple(Counter(mu).items())
    out = []
    for ks in product(*(range(m+1) for _, m in items)):
        a = tuple(x for (x, m), k in zip(items, ks) for _ in range(k))
        b = tuple(x for (x, m), k in zip(items, ks) for _ in range(m-k))
        out.append((a, b, prod(comb(m, k) for (_, m), k in zip(items, ks))))
    return out

# Normalized coefficient z_mu [p_mu]Q_lambda / 2^len(mu).
@cache
def Q(lam, mu):
    if sum(lam) != sum(mu):
        return 0
    if len(lam) == 2:
        a, b = lam
        return sum(m * (1 if h == b else 2*(-1)**(b-h))
                   for u, _, m in splits(mu) if (h := sum(u)) <= b)
    return sum((-1)**(j+1) * m * Q((lam[0], lam[j]), u)
               * Q(lam[1:j]+lam[j+1:], v)
               for j in range(1, len(lam)) for u, v, m in splits(mu)
               if sum(u) == lam[0]+lam[j])

def spin(lam, mu):
    if any(x % 2 == 0 for x in mu):
        return 0  # All columns used here are over even permutations.
    padded = lam + ((0,) if len(lam) % 2 else ())
    return F(2)**((len(mu)-len(lam))//2) * Q(padded, mu)

for n in (11, 12, 13):
    shape = {'id': (), '3': (3,), 'D': (2,2), '5': (5,),
             '33': (3,3), '55': (5,5), '9': (9,),
             'DD': (2,2,2,2), '3D': (3,2,2)}
    mu = {t: p+(1,)*(n-sum(p)) for t, p in shape.items()}
    size = {t: factorial(n)//z(p) for t, p in mu.items()}
    rows = []
    # Work in 2.S_n: these inverse-closed unions in 2.A_n are also
    # 2.S_n-invariant, and multiplying their class sums is unchanged.
    for lam in partitions(n, n):
        beta = tuple(a+len(lam)-i-1 for i, a in enumerate(lam))
        rows.append((1, False, {t: ordinary(beta, p) for t, p in mu.items()}))
        if len(set(lam)) == len(lam):
            copies = 1 + (n-len(lam)) % 2
            rows.append((copies, True, {t: spin(lam, p) for t, p in mu.items()}))

    for t, p in mu.items():
        for u in mu:
            inner = sum(m*c[t]*c[u] for m, _, c in rows)
            assert inner == ((1+int(all(x%2 for x in p)))*z(p) if t == u else 0)

    groups = Counter()
    # Bits: 3+, 3-, D (both lifts), 5+, 5-. On odd cycle types "+"
    # denotes the lift with positive basic-spin character (lambda=(n,)).
    for mask in range(1, 32):
        p3, m3, D, p5, m5 = [(mask >> j) & 1 for j in range(5)]
        if p5 or m5:
            targets, case = ('55', '9'), f'5 used, {p5+m5} lift class(es)'
        elif D and (p3 or m3):
            targets, case = ('DD', '3D'), f'D and {p3+m3} class(es) of 3'
        elif D:
            targets, case = ('DD', '5'), 'D only'
        else:
            targets, case = ('33', '5'), f'3 only, {p3+m3} lift class(es)'

        coeff = [[F(0), F(0)] for _ in targets]
        for mult, is_spin, c in rows:
            e = -1 if is_spin else 1
            s = ((p3+e*m3)*size['3']*c['3'] + (p5+e*m5)*size['5']*c['5']
                 + (1+e)*D*size['D']*c['D'])
            w = F(mult*s*s, c['id'] * 2*factorial(n))
            for j, t in enumerate(targets):
                coeff[j][0] += w*c[t]
                coeff[j][1] += e*w*c[t]
        assert all(x.denominator == 1 and x >= 0 for pair in coeff for x in pair)
        counts = tuple(tuple(map(int, pair)) for pair in coeff)
        assert 0 < max(counts[0]) != max(counts[1]) and max(counts[1]) > 0
        groups[case, targets, counts] += 1
    print(f'n={n}: {sum(groups.values())} unions excluded; counts per fixed lift (+,-)')
    for (case, targets, counts), number in sorted(groups.items()):
        print(f'  {number:2} unions | {case}: {targets[0]} {counts[0]}, {targets[1]} {counts[1]}')
```
