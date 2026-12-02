```python
from math import comb, factorial, gcd
from itertools import accumulate
from time import monotonic

def gamma_rows(N):
    c = [0, 1]
    R = [None, [1]]
    for n in range(2, N + 1):
        c = [0] + [(n - 1) * c[k] + c[k - 1] for k in range(1, n)] + [1]
        d = n - 2
        diff, h = [0] * (d + 2), [0] * (d + 1)
        for k in range(1, n):
            gap = n - k
            for j, a in enumerate(R[k]):
                w = c[k] * a
                h[j] += w
                if gap >= 2:
                    diff[j + 1] += w
                    diff[j + gap] -= w
        rn = list(accumulate(diff))[:-1]
        R.append(rn)
        h = [a + b for a, b in zip(h, rn)]
        assert h == h[::-1] and h[0] == factorial(n - 1)
        g = []
        for i in range(d // 2 + 1):
            a = h[i]
            g.append(a)
            for j in range(d - 2*i + 1):
                h[i + j] -= a * comb(d - 2*i, j)
        assert not any(h) and all(a > 0 for a in g)
        yield n, g

# Descending coefficients. Divide only by positive scalars so that each
# remainder has the sign required by the ordinary rational Sturm chain.
def primitive(a):
    content = gcd(*a) if a else 1
    return [v // content for v in a]

def negrem(a, b):
    while a and len(a) >= len(b):
        u, v = b[0], a[0]
        common = gcd(u, v)
        m = abs(u) // common
        w = (v // common) * (1 if u > 0 else -1)
        a = [m * z for z in a[1:]]
        for j in range(len(b) - 1):
            a[j] -= w * b[j + 1]
        while a and a[0] == 0:
            a = a[1:]
    return primitive([-v for v in a])

def variations(signs):
    s = [v > 0 for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    a = primitive(g[::-1])
    d = len(a) - 1
    b = primitive([z * (d-i) for i, z in enumerate(a[:-1])])
    chain = [a]
    while b:
        chain.append(b)
        if len(b) == 1:
            break
        a, b = b, negrem(a, b)
    if len(chain[-1]) > 1:
        from sympy import Poly, symbols, ZZ
        t = symbols("t")
        p = Poly.from_list(g[::-1], t, domain=ZZ)
        return sturm([int(z) for z in reversed(p.sqf_part().all_coeffs())])
    vm = variations([p[0] * (-1)**(len(p)-1) for p in chain])
    vz = variations([p[-1] for p in chain])
    return d, vm, vz

start = monotonic()
results = []
for n, g in gamma_rows(80):
    if n < 8:
        continue
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    dq, vm, vz = sturm(g)
    results.append((n, len(g)-1, dq, vm, vz))
    if n <= 12 or vm-vz != dq:
        print("n, G ascending, deg Q, V(-inf), V(0):", n, g, dq, vm, vz, flush=True)
    if vm-vz != dq or monotonic()-start > 190:
        break
print("Exact rows (n, deg G, deg Q, V(-inf), V(0)):", results)
print("Last n, G leading coefficient, G(1):", n, g[-1], sum(g))
print("Elapsed seconds:", round(monotonic()-start, 2))
```
