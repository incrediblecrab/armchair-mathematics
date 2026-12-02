```python
from itertools import accumulate
from math import factorial, gcd
from time import monotonic

# Coefficients in ascending order. Normalize by positive factors only.
def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v // g for v in a] if g > 1 else a

def sturm(f):
    a = primitive(f[:])
    b = primitive([i * a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        r = a[:]
        while r and len(r) >= len(b):
            shift = len(r) - len(b)
            scale = abs(b[-1])
            t = r[-1] if b[-1] > 0 else -r[-1]
            g = gcd(scale, t)
            scale, t = scale // g, t // g
            r = [scale * v for v in r]
            for j, v in enumerate(b):
                r[shift + j] -= t * v
            while r and r[-1] == 0:
                r.pop()
        a, b = b, primitive([-v for v in r])
    return chain

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def certificate(f):
    chain = sturm(f)
    if len(chain[-1]) > 1:
        from sympy import Poly, symbols
        x = symbols("x")
        L = Poly.from_list(f[::-1], x).sqf_part()
        chain = sturm([int(v) for v in reversed(L.all_coeffs())])
    return (len(chain[0]) - 1,
            variations(p[-1] * (-1)**(len(p)-1) for p in chain),
            variations(p[0] for p in chain))

start = monotonic()
F = [None, [1]]
stirling = [0, 1]
rows = []
for b in range(2, 73):
    prev = stirling + [0]
    stirling = [0] + [k * prev[k] + prev[k-1] for k in range(1, b+1)]
    diff = [0] * (b + 1)
    for k in range(1, b):
        d = b - k
        weight = -((-1)**d) * stirling[k]
        # Multiply F_k by 1+x+...+x^d using coefficient range additions.
        for j, v in enumerate(F[k]):
            t = weight * v
            diff[j] += t
            diff[j+d+1] -= t
    f = list(accumulate(diff[:b]))
    f[-1] += (-1)**(b-1)
    assert f.pop() == 0
    assert f == f[::-1] and f[0] == factorial(b-1)
    F.append(f)
    if b == 7:
        assert f == [720, 15098, 56118, 56118, 15098, 720]
    if b < 9:
        continue
    deg, vm, v0 = certificate(f)
    rows.append((b, deg, vm, v0))
    if b == 9:
        print("F_9 ascending:", f, flush=True)
    if vm - v0 != deg:
        print("COUNTEREXAMPLE: N, deg L, V(-inf), V(0):", rows[-1],
              "\nF_N ascending:", f, flush=True)
        break
    if b % 10 == 0:
        print("through", rows[-1], "elapsed seconds", round(monotonic()-start, 2), flush=True)
    if monotonic() - start > 180:
        break
print("(N, deg L, V(-inf), V(0)):", rows)
```
