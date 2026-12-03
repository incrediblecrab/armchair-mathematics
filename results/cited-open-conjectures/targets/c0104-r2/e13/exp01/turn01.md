```python
from itertools import combinations, permutations
from math import comb, lcm, prod
from operator import mul
from fractions import Fraction

m, degree = 21, 22
I = tuple(range(5))
Js = list(combinations(range(27), 5))
G = [(j[0],) + tuple(y-x-1 for x, y in zip(j, j[1:])) for j in Js]
index = {g: k for k, g in enumerate(G)}
V = [prod(y-x for x, y in combinations(j, 2)) for j in Js]
L = 1
for v in V:
    L = lcm(L, v)
assert len(index) == len(Js) == comb(27, 5) == 80730

# Encode S=a+b=1, Q=ab=B. At Q=1 each paired factor is
# coefficientwise bounded by (1+30t)^2. Thus C bounds the absolute
# coefficients in Q of the degree-21 layer of any sampled determinant.
# Even after scaling by L/V and differencing, balanced digits are exact.
C = 120 * comb(145, m) * 30**m
bits = (2 * C * L * 2**degree).bit_length()
B = 1 << bits
half, mask = B//2, B-1
P = []
for n in range(31):
    p = [1] + [0]*m
    for h in range(1, (n+1)//2):
        q = h*(n-h) + (n-2*h)**2 * B
        for k in range(m, 0, -1):
            p[k] += n*p[k-1] + (q*p[k-2] if k >= 2 else 0)
    if n and n % 2 == 0:
        for k in range(m, 0, -1):
            p[k] += (n//2)*p[k-1]
    P.append(p)

def conv(p, q):
    return [sum(map(mul, p[:k+1], q[k::-1])) for k in range(m+1)]

rows = list(combinations(I, 2))
ri = {r: k for k, r in enumerate(rows)}
pair = {}
for d, e in combinations(range(27), 2):
    entries = []
    for i, j in rows:
        a = conv(P[i+d], P[j+e])
        b = conv(P[i+e], P[j+d])
        entries.append(tuple(x-y for x, y in zip(a, b)))
    pair[d, e] = entries

# Laplace expansion on the first two columns; reverse the triple's
# t-coefficients so that the final dot product extracts exactly t^21.
left = {key: sum(val, ()) for key, val in pair.items()}
right = {}
for d, e, f in combinations(range(2, 27), 3):
    tail = []
    ef = pair[e, f]
    for r in rows:
        i, j, k = (z for z in I if z not in r)
        a = conv(P[i+d], ef[ri[j, k]])
        b = conv(P[j+d], ef[ri[i, k]])
        c = conv(P[k+d], ef[ri[i, j]])
        sign = (-1)**(sum(r)+1)
        tail.extend(sign*(a[h]-b[h]+c[h]) for h in range(m, -1, -1))
    right[d, e, f] = tuple(tail)

values = [(L//v)*sum(map(mul, left[j[:2]], right[j[2:]]))
          for j, v in zip(Js, V)]
del pair, left, right
weights = [[comb(m-2*h, u-h) for h in range(u+1)] for u in range(11)]

def original(z):
    c = []
    for _ in range(11):
        digit = ((z + half) & mask) - half
        c.append(digit)
        z = (z-digit) >> bits
    assert z == 0
    return tuple(sum(map(mul, w, c)) for w in weights)

def support(g):
    t = sum((5-h)*x for h, x in enumerate(g)) - 1
    return t >= 5 or (t == 4 and g[0] == 0)

def pred(g, h):
    return g[:h] + (g[h]-1,) + g[h+1:]

def direct(j, u):
    # Independent original-basis coefficient from the 120 products in (8.1).
    v = m-u
    ans = 0
    for s in permutations(I):
        p = [[0]*(v+1) for _ in range(u+1)]
        p[0][0] = 1
        for i in I:
            n = i+j[s[i]]
            for h in range(1, n):
                for a in range(u, -1, -1):
                    for b in range(v, -1, -1):
                        if a:
                            p[a][b] += h*p[a-1][b]
                        if b:
                            p[a][b] += (n-h)*p[a][b-1]
        ans += (-1)**sum(x>y for x,y in combinations(s,2)) * p[u][v]
    return ans

minimal = []
min_witness = None
raw_bad = 0
candidate = None
for k, (g, z) in enumerate(zip(G, values)):
    ok = support(g)
    a = original(z)
    raw_bad += sum((x <= 0 if ok else x != 0) for x in a)
    if min(a) < 0 and candidate is None:
        candidate = (k, a.index(min(a)), min(a))
    if ok and all(not support(pred(g,h)) for h in I if g[h]):
        minimal.append(g)
        u = a.index(min(a))
        val, rem = divmod(a[u]*V[k], L)
        assert not rem
        w = (val, g, u)
        min_witness = w if min_witness is None else min(min_witness, w)
print("simplex points, support mismatches, minimal gaps, least original coefficient on minima:",
      len(G), raw_bad, len(minimal), min_witness, flush=True)
if candidate is not None:
    k, u, z = candidate
    val = direct(Js[k], u)
    assert val*L == z*V[k] and val < 0
    print("independently verified negative:", I, Js[k], 10+sum(Js[k])-m, u, m-u, val)

delta = values.copy()
for h in I:
    for g in G:
        if g[h]:
            continue
        line = [index[g[:h]+(i,)+g[h+1:]] for i in range(degree-sum(g)+1)]
        z = [delta[k] for k in line]
        for k in line:
            delta[k] = z[0]
            z = [b-a for a, b in zip(z, z[1:])]

outside = (1,2,3,4,13)
outside_J = tuple(h+sum(outside[:h+1]) for h in I)
outside_value = 0
counts = [[0,0,0] for _ in range(11)]  # negative, zero, positive
delta_bad = 0
first_neg = None
for g, z in zip(G, delta):
    a = original(z)
    ok = support(g)
    for u, x in enumerate(a):
        counts[u][1+(x>0)-(x<0)] += 1
        delta_bad += (x <= 0 if ok else x != 0)
        if x < 0 and first_neg is None:
            first_neg = (g, u, Fraction(x,L))
    if all(x<=y for x,y in zip(g,outside)):
        outside_value += a[10]*prod(comb(y,x) for x,y in zip(g,outside))
print("Newton counts by split (negative,zero,positive):", counts)
print("Newton totals:", tuple(map(sum, zip(*counts))),
      "Newton support mismatches:", delta_bad, "first negative difference:", first_neg)

outside_value, rem = divmod(outside_value*prod(y-x for x,y in combinations(outside_J,2)), L)
assert not rem and outside_value == direct(outside_J,10)
print("outside-simplex original certificate (J,t,u,v,coefficient):",
      outside_J, 10+sum(outside_J)-m, 10, 11, outside_value)
for j in [(0,1,2,3,9), (1,2,3,4,5)]:
    k = Js.index(j)
    a = direct(j,10)
    assert a*L == original(values[k])[10]*V[k]
    print("boundary original certificate (J,t,u,v,coefficient):", j, 4, 10, 11, a)
```
