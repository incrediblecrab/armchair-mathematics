```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, prod

def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
    return r

def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

# Enumerate the elementary divisors of invertible binary 6-by-6 matrices.
N = 6
irreducibles, blocks = [], []
for d in range(1, N + 1):
    for f in range(2**d + 1, 2**(d + 1), 2):
        if any(rem(f, g) == 0 for g in irreducibles):
            continue
        irreducibles.append(f)
        h = 1
        for k in range(1, N // d + 1):
            h = mul(h, f)
            blocks.append((f, d, k, h))

def forms(left, start=0, chosen=()):
    if left == 0:
        yield chosen
    for i in range(start, len(blocks)):
        f, d, k, h = blocks[i]
        if d*k <= left:
            yield from forms(left - d*k, i, chosen + (blocks[i],))

planes = [(a, b, a ^ b) for a in range(1, 64)
          for b in range(a + 1, 64) if b < (a ^ b)]
order = prod(64 - 2**i for i in range(N))
missed = Counter()
total = count = der = 0
for form in forms(N):
    parts = defaultdict(list)
    columns = []
    for f, d, k, h in form:
        parts[f].append(k)
        offset, s = len(columns), d*k
        columns.extend(1 << (offset + i) for i in range(1, s))
        columns.append((h ^ (1 << s)) << offset)
    image = [0]
    for col in columns:
        image += [v ^ col for v in image]
    centralizer = F(1)
    for f, ks in parts.items():
        Q = 2**(f.bit_length() - 1)
        centralizer *= Q**sum(min(i, j) for i in ks for j in ks)
        for m in Counter(ks).values():
            centralizer *= prod(1 - F(1, Q**i) for i in range(1, m + 1))
    size = F(order, centralizer)
    assert size.denominator == 1
    total += size
    count += 1
    if not any(image[a] in (a,b,c) and image[b] in (a,b,c)
               for a,b,c in planes):
        key = (tuple(sorted((d,k) for f,d,k,h in form)), int(centralizer))
        missed[key] += 1
        der += size
assert total == order and len(planes) == 651
print("PSL_6(2): degree, classes, order, derangements, delta:",
      len(planes), count, order, der, der/order)
print("missed classes: ((irreducible degree, block length), ...), centralizer, multiplicity")
for (shape, cent), mult in sorted(missed.items()):
    print(shape, cent, mult)

# a is the exponent of the prescribed determinant in a cyclic generator.
def determinant_fibers(q, N):
    m = q - 1
    P = [[F(0)]*m for _ in range(N + 1)]
    good = {}
    for n in range(3, N + 1):
        e = gcd(2, n)
        g = gcd(n//e, m)
        b = F(q**e - 1, q**n - 1)
        good[n] = [1 - g*b if a % g == 0 else F(1) for a in range(m)]
        for a in range(m):
            P[n][a] = (good[n][a] + sum(
                good[j][t] * P[n-j][(a-t) % m]
                for j in range(3, n) for t in range(m)) / F(m)) / n
    return P

c = F(197, 1000)
p = [row[0] for row in determinant_fibers(2, 13)]
p[0] = F(1)
boundary = [p[n] + p[n-1] for n in (4,5,6)]
assert boundary[-1] == der/order
print("binary delta at n=4,5,6:", *boundary)
print("minimum p_n on 6..13, and index:", min((p[n], n) for n in range(6,14)))
# b_(j+2) < b_j/4, so sum_{j>=3} b_j < 16/35;
# for j>=9, b_j <= max(b_9,b_10) = 1/341.
slack = (1 - F(1,341))*(1 + sum(p[3:6])) - (8 + F(16,35))*c
assert min(p[6:]) > c and slack > 0 and 2*c > boundary[-1] > F(89,325)
print("uniform tail induction slack:", slack)
print("exact gap above 89/325:", der/order - F(89,325))
for q in (3,4,5,7,8,9):
    P = determinant_fibers(q, 13)
    delta = [P[n][0] + sum(P[n-1])/F(q-1) for n in range(4,14)]
    assert all(v >= p[n] + p[n-1] for n,v in enumerate(delta,4))
    print("q, delta at n=6, minimizing n on 4..13:",
          q, delta[2], min(range(4,14), key=lambda n: delta[n-4]))
```
