```python
from collections import Counter, deque
from fractions import Fraction
from math import comb
from sympy import primerange

# Bit j is the coefficient of x^j over F_2.
def rem(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a

def test(n):
    residues = {j*j % n for j in range(1, n)}
    modulus = (1 << n) | 1
    ones = (1 << n) - 1
    q = gcd(modulus, sum(1 << j for j in residues))
    c = q ^ (q << 1)
    m = (n - 1) // 2
    assert q.bit_length() == m + 1 and rem(modulus, c) == rem(ones, q) == 0
    qb = [q << j for j in range(m + 1)]
    cb = [c << j for j in range(m)]
    assert all((a & b).bit_count() % 2 == 0 for a in qb for b in cb)

    # Exhaust Q in Gray order; extension appends the parity bit.
    weights = [0] * (n + 1)
    weights[0] = 1
    word = 0
    for j in range(1, 1 << len(qb)):
        word ^= qb[(j & -j).bit_length() - 1]
        weights[word.bit_count()] += 1
    w = next(j for j in range(1, n + 1) if weights[j])
    delta = min(j + j % 2 for j in range(1, n + 1) if weights[j])
    assert delta == w + 1 and all((j + j % 2) % 4 == 0 for j in range(n + 1) if weights[j])
    t = (w - 1) // 2
    volume = sum(comb(n, j) for j in range(t + 1))
    print(f"n={n} gQ={q:#x} gC={c:#x} delta={delta} w={w} A_w={weights[w]}"
          f" t={t} ball={volume} required={1<<m} deficit={(1<<m)-volume}")
    if n > 31:
        return

    # Cosets of C are remainders modulo c. Translation makes one BFS sufficient.
    steps = [rem(1 << j, c) for j in range(n)]
    assert len(set(steps)) == n and 0 not in steps
    anti = rem(ones, c)
    dist = [-1] * (1 << (m + 1))
    dist[0] = 0
    todo = deque([0])
    while todo:
        x = todo.popleft()
        for s in steps:
            y = x ^ s
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                todo.append(y)
    assert min(dist) == 0 and dist[anti] == w
    d = max(dist)
    profiles = [{} for _ in range(d + 1)]
    for x, i in enumerate(dist):
        down = sum(dist[x ^ s] == i - 1 for s in steps)
        up = sum(dist[x ^ s] == i + 1 for s in steps)
        profiles[i].setdefault((down, n - down - up, up), x)
    print(" d=", d, "layers=", sorted(Counter(dist).items()),
          "antipode_distance_sums=", sorted(Counter(i + dist[x ^ anti] for x, i in enumerate(dist)).items()))
    for i, layer in enumerate(profiles):
        if len(layer) > 1:
            print(" NOT DR: layer", i, "(c_i,a_i,b_i) and witness remainder:",
                  [(p, hex(x)) for p, x in list(layer.items())[:2]])
            return

    rows = [next(iter(layer)) for layer in profiles]
    theta = n - 2*w  # Quotient characters are indexed by Q=C^perp.
    u = [Fraction(1), Fraction(theta, n)]
    for i in range(1, d):
        ci, ai, bi = rows[i]
        u.append(((theta - ai)*u[i] - ci*u[i-1]) / bi)
    ci, ai, bi = rows[d]
    assert (theta - ai)*u[d] == ci*u[d-1] and u[d] == -1
    scores = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2 + 1, d + 1)}
    print(" DR: b=", [b for _, _, b in rows[:-1]], "c=", [z for z, _, _ in rows[1:]],
          "theta1=", theta, "cosines=", [str(v) for v in u],
          "scores=", {i: str(v) for i, v in scores.items()},
          "maximizers=", [i for i in scores if scores[i] == max(scores.values())])

for n in (7, 23, 31, 47):
    test(n)

# Independent parameter screen: allow EVERY radius, without assuming known QR distances.
primes = [int(n) for n in primerange(7, 4096) if n % 8 == 7]
hits = []
for n in primes:
    target = 1 << ((n - 1) // 2)
    t, term, volume = 0, 1, 1
    while volume < target:
        t += 1
        term = term * (n - t + 1) // t
        volume += term
    if volume == target:
        hits.append((n, t))
print("Sphere equality through 4095:", len(primes), "eligible primes; (n,t) hits =", hits)
```
