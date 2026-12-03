```python
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
from shutil import which

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def ambient(n):
    classes = {}
    for t in partitions(n):
        if (n - len(t)) % 2:
            continue
        z = prod(k**m * factorial(m) for k, m in Counter(t).items())
        split = len(set(t)) == len(t) and all(k % 2 for k in t)
        for half in ((0, 1) if split else (None,)):
            classes[t, half] = factorial(n) // (z * (1 + split))
    assert sum(classes.values()) == factorial(n) // 2
    return classes

def class_key(g):
    cycles, seen = [], set()
    for i in range(len(g)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                c.append(j)
                seen.add(j)
                j = g[j]
            cycles.append(c)
    cycles.sort(key=len)
    t = tuple(map(len, cycles))
    assert (len(g) - len(t)) % 2 == 0
    if len(set(t)) != len(t) or any(k % 2 == 0 for k in t):
        return t, None
    # Images of consecutive letters under a conjugator from the standard cycles.
    a = sum(cycles, [])
    return t, sum(x > y for i, x in enumerate(a) for y in a[i+1:]) % 2

def examine(name, n, group, expected):
    assert len(group) == expected
    hit = {class_key(g) for g in group}
    sizes = ambient(n)
    assert hit <= sizes.keys()
    missed = {key: size for key, size in sizes.items() if key not in hit}
    D, order = sum(missed.values()), factorial(n) // 2
    print(name, "index", order // expected, "missed classes", len(missed),
          "D", D, "delta", Fraction(D, order), "325D-89|A_n|", 325*D-89*order)
    if n <= 8:
        print("  missed (ascending cycle lengths, split half):", missed)
    return D

linear = []
for a, b, c in permutations(range(1, 8), 3):
    if a ^ b ^ c:
        linear.append(bytes([0, a, b, a^b, c, a^c, b^c, a^b^c]))
control = {bytes(y-1 for y in g[1:]) for g in linear}
assert examine("A7/GL3(2)", 7, control, 168) == 784

def generated(n, gens, expected):
    identity = bytes(range(n))
    tables = [bytes(g) + bytes(range(n, 256)) for g in gens]
    found, stack = {identity}, [identity]
    while stack:
        x = stack.pop()
        for table in tables:
            y = x.translate(table)
            if y not in found:
                found.add(y)
                assert len(found) <= expected, "unexpected generator group order"
                stack.append(y)
    assert len(found) == expected
    return found

def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return r

F = range(8)
inv = [8] + [next(y for y in F if mul(x, y) == 1) for x in range(1, 8)] + [0]
p9 = generated(9, [[x^1 for x in F]+[8], [mul(2,x) for x in F]+[8],
                   inv, [mul(x,x) for x in F]+[8]], 1512)
examine("A9/PGammaL2(8)", 9, p9, 1512)

def perm(n, *cycles):
    g = list(range(n))
    for c in cycles:
        for x, y in zip(c, c[1:] + c[:1]):
            g[x-1] = y-1
    return bytes(g)

for n, expected in ((11, 7920), (12, 95040)):
    gens = [perm(n, tuple(range(1, 12))), perm(n, (3,7,11,8), (4,10,5,6))]
    if n == 12:
        gens.append(perm(n, (1,12), (2,11), (3,6), (4,8), (5,9), (7,10)))
    examine(f"A{n}/M{n}", n, generated(n, gens, expected), expected)

affine = {bytes(y^b for y in g) for g in linear for b in F}
D8 = examine("A8/AGL3(2)", 8, affine, 1344)

# Jordan's prime-cycle theorem: every marked class misses EVERY proper
# primitive H < A_n. Ignore composite lengths, even if they could help.
bounds = {}
for n in range(8, 17):
    primes = [p for p in (3,5,7,11,13) if p <= n-3]
    forced = sum(size for (t, half), size in ambient(n).items()
                 if any(t.count(p) == 1 and all(k == p or k % p for k in t)
                        for p in primes))
    bounds[n] = Fraction(forced, factorial(n)//2)
    print("universal prime-cycle lower bound", n, forced, bounds[n])
print("minimum lower bound", min(bounds.values()),
      "attained A8 fraction", Fraction(D8, factorial(8)//2))
print("GAP available:", which("gap") is not None)
```
