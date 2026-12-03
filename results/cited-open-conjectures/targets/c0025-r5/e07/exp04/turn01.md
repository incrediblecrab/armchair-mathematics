```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod

N = 12

def unitary_order(n):
    return 2**(n*(n-1)//2) * prod(2**j - (-1)**j for j in range(1, n+1))

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

def centralizer_factor(d, p):
    Q = 2**d
    colsq = sum(sum(k >= j for k in p)**2 for j in range(1, p[0]+1))
    js = [j for m in Counter(p).values() for j in range(1, m+1)]
    return Q**(colsq-sum(js)) * prod(Q**j - (-1)**(d*j) for j in js)

# Eigenvalues are odd-denominator fractions mod 1; unitary Frobenius is x -> -2x.
# An orbit of exact length d occurs uniquely at denominator modulus M=|(-2)^d-1|.
classes = [[] for _ in range(N+1)]
classes[0] = [((), 1, 0)]
orbit_counts = Counter()
for d in range(1, N+1):
    M = 2**d - (-1)**d
    seen = set()
    options = [(s, p, centralizer_factor(d, p))
               for s in range(1, N//d+1) for p in partitions(s, s)]
    for e in range(M):
        if e in seen:
            continue
        cycle = []
        x = e
        while x not in seen:
            seen.add(x)
            cycle.append(x)
            x = -2*x % M
        if len(cycle) != d:
            continue
        a, rem = divmod(sum(cycle) % M, M//3)
        assert not rem and a == ((-1)**(d+1)*e) % 3
        orbit_counts[d, a] += 1
        for n in range(N, d-1, -1):
            for s, p, c in options:
                if d*s <= n:
                    classes[n].extend(
                        (t + (((d, e), p),), b*c, (r+a*s) % 3)
                        for t, b, r in classes[n-d*s]
                    )

def retained(t):
    scalar = [k for (d,e), p in t if d == 1 for k in p]
    return 2 not in scalar and scalar.count(1) <= 1

def orthogonal_sum(t, u):
    parts = dict(t)
    for o, p in u:
        parts[o] = tuple(sorted(parts.get(o, ()) + p, reverse=True))
    return tuple(sorted(parts.items()))

# Independent plane test: image of all full-unitary stabilizer classes U2 x U10.
fixers = {orthogonal_sum(t, u) for t, _, _ in classes[2] for u, _, _ in classes[10]}
assert all(retained(t) == (t not in fixers) for t, _, _ in classes[12])

print("length : orbit counts by determinant exponent 0,1,2")
for d in range(1, N+1):
    print(d, tuple(orbit_counts[d,a] for a in range(3)))

for n in (6, 9, 12):
    U = unitary_order(n)
    total = [0]*3
    rows = defaultdict(lambda: [0, 0])
    for t, c, a in classes[n]:
        size, rem = divmod(U, c)
        assert not rem
        total[a] += size
        if a == 0 and retained(t):
            profile = tuple(sorted((d for (d,e), p in t if d > 1 for _ in range(sum(p))),
                                   reverse=True))
            rows[profile][0] += 1
            rows[profile][1] += size
    assert total == [U//3]*3
    z = gcd(3, n)
    G = U//(3*z)
    D, rem = divmod(sum(pair[1] for pair in rows.values()), z)
    assert not rem
    print("n, PSU order, derangements, delta:", n, G, D, Fraction(D, G))
    if n == 12:
        print("degree:", U//(unitary_order(2)*unitary_order(10)))
        print("U classes, determinant-one U classes, retained determinant-one U classes:",
              len(classes[n]), sum(a == 0 for _,_,a in classes[n]),
              sum(pair[0] for pair in rows.values()))
        print("325D-89|G|:", 325*D-89*G)
        print("nonscalar orbit lengths (repeated by partition weight); class count; SU mass")
        for profile, (count, size) in sorted(rows.items(), key=lambda item: -item[1][1]):
            print(profile, count, Fraction(size, U//3))
```
