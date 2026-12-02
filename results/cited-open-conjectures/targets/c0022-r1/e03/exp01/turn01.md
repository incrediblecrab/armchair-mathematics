```python
from collections import Counter, deque
from fractions import Fraction
from math import comb
from sympy import primerange

# GF(2)[x]: bit j is the coefficient of x^j.
def rem(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a

def qr_generators(p):
    residues = {j*j % p for j in range(1, p)}
    q = sum(1 << r for r in residues)
    g = gcd(q, (1 << p) | 1)  # odd-like QR code B
    h = g ^ (g << 1)          # even subcode C
    assert g.bit_length() - 1 == (p-1)//2 and g.bit_count() % 2 == 1
    assert rem((1 << p) | 1, h) == 0
    B = [g << j for j in range(p - g.bit_length() + 1)]
    C = [h << j for j in range(p - h.bit_length() + 1)]
    assert len(B) + len(C) == p
    assert all((b & c).bit_count() % 2 == 0 for b in B for c in C)
    return B, h

def weights(basis):
    # Gray order: consecutive words differ by just one basis vector.
    hist = Counter({0: 1})
    word = 0
    for j in range(1, 1 << len(basis)):
        word ^= basis[(j & -j).bit_length() - 1]
        hist[word.bit_count()] += 1
    return hist

def certify_graph(p, h, hist):
    # The residue modulo h is a complete coset label for F_2^p/C.
    size = 1 << (h.bit_length() - 1)
    steps = [rem(1 << j, h) for j in range(p)]
    assert len(set(steps)) == p and 0 not in steps
    dist = [-1] * size
    dist[0] = 0
    queue = deque([0])
    while queue:
        x = queue.popleft()
        for s in steps:
            y = x ^ s
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                queue.append(y)
    assert min(dist) == 0
    d = max(dist)
    rows = [set() for _ in range(d+1)]
    for x, i in enumerate(dist):
        changes = Counter(dist[x ^ s] - i for s in steps)
        rows[i].add((changes[-1], changes[0], changes[1]))
    # Translations are automorphisms, so this checks every base vertex.
    assert all(len(row) == 1 for row in rows)
    c, a, b = zip(*(next(iter(row)) for row in rows))
    spectrum = sorted((p - 2*j for j in hist), reverse=True)
    assert len(spectrum) == d+1
    theta = spectrum[1]
    u = [Fraction(1), Fraction(theta, p)]
    for i in range(1, d):
        u.append(((theta-a[i])*u[i] - c[i]*u[i-1])/b[i])
    assert theta*u[d] == c[d]*u[d-1] + a[d]*u[d]
    antipodal_distance = dist[rem((1 << p)-1, h)]
    assert antipodal_distance == d and u[d] == -1
    scores = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1, d+1)}
    print("  graph:", size, "vertices; array", b[:-1], c[1:],
          "; theta1 =", theta, "; all-ones distance =", antipodal_distance)
    print("  cosines:", ", ".join(map(str, u)))
    print("  (2) scores:", {i: str(v) for i, v in scores.items()},
          "; winners:", [i for i in scores if scores[i] == max(scores.values())])

for p in (7, 23, 31, 47):
    B, h = qr_generators(p)
    hist = weights(B)
    w = min(j for j in hist if j)
    e = (w-1)//2
    assert w % 2 == 1 and all(hist[j] == hist[p-j] for j in hist)
    volume = sum(comb(p, j) for j in range(e+1))
    print("p =", p, "; g =", hex(B[0]), "; weights =", sorted(hist),
          "; distinct weights vs w+1 =", (len(hist), w+1),
          "; ball volume vs required =", (volume, 1 << (p-len(B))))
    if len(hist) == w+1 and volume == 1 << (p-len(B)):
        certify_graph(p, h, hist)

# Independent necessary-condition scan: use no tables of QR minimum weights
# and try every possible perfect radius, stopping only once the volume is too big.
primes = [p for p in primerange(7, 10001) if p % 8 == 7]
hits = []
for p in primes:
    target = 1 << ((p-1)//2)
    term = volume = 1
    e = 0
    while volume < target:
        term = term*(p-e)//(e+1)
        e += 1
        volume += term
    if volume == target:
        hits.append((p, e))
print("Sphere equality through 10000:", len(primes), "eligible primes; (p,e) =", hits)
```
