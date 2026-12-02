```python
from itertools import accumulate
from math import comb, factorial, gcd
from time import monotonic

# Coefficients are in ascending order. B indexes the number of blocks,
# not the rank: L(M(K_n)) is the partition lattice of rank n-1.
def gamma_rows(limit):
    c = [0, 1]
    B = [None, [1]]
    for n in range(2, limit + 1):
        c = [0] + [c[b-1] + ((n-1)*c[b] if b < n else 0)
                   for b in range(1, n+1)]
        delta = [0] * n
        for b in range(1, n-1):
            for j, v in enumerate(B[b]):
                w = c[b] * v
                delta[j+1] += w
                delta[j+n-b] -= w
        B.append(list(accumulate(delta))[:-1])

        d = n - 2
        h = [0] * (d+1)
        for b in range(1, n+1):
            for j, v in enumerate(B[b]):
                h[j] += c[b] * v
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for k in range(d//2 + 1):
            v = h[k]
            g.append(v)
            for j in range(d-2*k+1):
                h[k+j] -= v * comb(d-2*k, j)
        assert not any(h)
        yield n, g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    return [v // z for z in [gcd(*p)] for v in p] if p else []

def sturm(p):
    p = primitive(p[:])
    q = primitive([i*p[i] for i in range(1, len(p))])
    chain = [p]
    while q:
        chain.append(q)
        r = p[:]
        while r and len(r) >= len(q):
            a, b = r[-1], q[-1]
            z = gcd(a, b)
            scale = abs(b) // z   # Positive: preserves the Sturm signs.
            mult = (a // z) * (1 if b > 0 else -1)
            offset = len(r) - len(q)
            r = [scale*v for v in r]
            for j, v in enumerate(q):
                r[offset+j] -= mult*v
            while r and not r[-1]:
                r.pop()
        p, q = q, primitive([-v for v in r])
    return chain

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

start = monotonic()
cleared = []
for n, g in gamma_rows(72):
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n < 9:
        continue
    chain = sturm(g)
    if len(chain[-1]) > 1:
        from sympy import Poly, symbols
        t = symbols("t")
        s = Poly.from_list(g[::-1], gens=t).sqf_part()
        chain = sturm([int(v) for v in reversed(s.all_coeffs())])
    d = len(chain[0]) - 1
    vm = variations(p[-1] * (-1)**(len(p)-1) for p in chain)
    v0 = variations(p[0] for p in chain)
    assert g[0] > 0
    if n in (9, 10) or vm-v0 != d:
        print(f"n={n} G (constant first)={g}", flush=True)
    if vm-v0 != d:
        print(f"CANDIDATE n={n}: deg(S)={d}, V(-inf)={vm}, V(0)={v0}", flush=True)
        break
    cleared.append((n, d, vm, v0))
    if monotonic() - start > 210:
        break

print("Cleared (n, deg(S), V(-inf), V(0)):", cleared)
print("Seconds:", round(monotonic()-start, 2))
```
