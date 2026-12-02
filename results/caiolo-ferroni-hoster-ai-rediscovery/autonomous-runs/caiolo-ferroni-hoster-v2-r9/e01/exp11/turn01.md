```python
from math import comb, gcd
from sympy import Poly, symbols, ZZ

t = symbols("t")

def primitive(a):
    while a and a[-1] == 0:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v // g for v in a]

def negrem(a, b):
    # Positive scaling preserves the signs in the Sturm chain.
    a = a[:]
    while len(a) >= len(b):
        k = len(a) - len(b)
        g = gcd(a[-1], b[-1])
        u = abs(b[-1]) // g
        v = (a[-1] // g) * (1 if b[-1] > 0 else -1)
        a = [u*z for z in a]
        for j, z in enumerate(b):
            a[k+j] -= v*z
        a = primitive(a)
    return [-z for z in a]

def variations(s):
    s = [v > 0 for v in s if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    a = primitive(g[:])
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        a, b = b, negrem(a, b)
    if len(a) > 1:
        f = Poly.from_list(g[::-1], t, domain=ZZ).sqf_part()
        return sturm([int(z) for z in reversed(f.all_coeffs())])
    vm = variations([p[-1] * (-1)**(len(p)-1) for p in chain])
    vz = variations([p[0] for p in chain])
    return len(chain[0])-1, vm, vz

def scan(q, limit):
    row, h, kernel = [1], [[1]], [None, [1]]
    checks, repeated = [], []
    for n in range(1, limit+1):
        row = [1] + [row[d-1] + q**d * row[d] for d in range(1, n)] + [1]
        if n > 1:
            p = kernel[-1]
            Q = q**(n-1)
            kernel.append([a-b for a, b in zip([0]+[Q*z for z in p], p+[0])])
        p = [0]*n
        for d in range(1, n+1):
            for i, a in enumerate(kernel[d]):
                c = row[d]*a
                for j, b in enumerate(h[n-d]):
                    p[i+j] += c*b
        h.append(p)
        assert p == p[::-1] and p[0] == q**comb(n, 2)
        if n < 5:
            continue
        D = n-1
        g = []
        for k in range(D//2+1):
            g.append(p[k] - sum(a*comb(D-2*j, k-j) for j, a in enumerate(g)))
        assert g[-1] > 0 and g[0] > 0
        sd, vm, vz = sturm(g)
        if vm-vz != sd:
            print("COUNTEREXAMPLE (r,q) =", (n,q))
            print("h, ascending =", p)
            print("gamma, ascending =", g)
            print("square-free degree, V(-inf), V(0) =", (sd, vm, vz), flush=True)
            return False
        if sd != len(g)-1:
            repeated.append(n)
        checks.append((n,sd,vm,vz))
        if (q,n) == (2,5):
            print("binary rank 5: h =", p, "gamma =", g, "Sturm =", checks[-1], flush=True)
    print("q =", q, "all ranks 5..", limit, "passed;", len(checks), "tests;",
          "last (rank,sqfree_degree,V(-inf),V(0)) =", checks[-1],
          "ranks with repeated gamma roots =", repeated, flush=True)
    return True

for q, limit in [(2,48), (3,36), (4,32), (5,30), (7,28), (8,28), (9,28)]:
    if not scan(q, limit):
        break
```
