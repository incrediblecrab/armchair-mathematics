```python
from itertools import accumulate
from math import comb, factorial, gcd
from time import monotonic

# Coefficients are in ascending order. Only positive rescalings are
# allowed when simplifying a member of the Sturm chain.
def primitive(p):
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [a // g for a in p]

def sturm(p):
    a = primitive(p[:])
    b = primitive([i * a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        r = a[:]
        while len(r) >= len(b):
            shift = len(r) - len(b)
            g = gcd(r[-1], b[-1])
            u = abs(b[-1]) // g
            v = (r[-1] // g) * (1 if b[-1] > 0 else -1)
            r = [u * t for t in r]
            for i, t in enumerate(b):
                r[shift + i] -= v * t
            while r and r[-1] == 0:
                r.pop()
        a, b = b, primitive([-t for t in r])
    return chain

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def certificate(gamma):
    chain = sturm(gamma)
    if len(chain[-1]) > 1:
        from sympy import Poly, symbols, ZZ
        z = symbols("z")
        f = Poly.from_list(gamma[::-1], z, domain=ZZ).sqf_part()
        chain = sturm([int(a) for a in reversed(f.all_coeffs())])
    d = len(chain[0]) - 1
    vm = variations(p[-1] * (-1)**(len(p)-1) for p in chain)
    v0 = variations(p[0] for p in chain)
    vp = variations(p[-1] for p in chain)
    return d, vm, v0, vp

start = monotonic()
c = [1]
T = [[]]
print("n deg(G) deg(sqf) V(-inf) V(0)", flush=True)
for n in range(1, 101):
    c = [(c[k-1] if k else 0) + (n-1)*(c[k] if k < n else 0)
         for k in range(n+1)]
    if n == 1:
        T.append([1])
        continue

    # A term a*x^j in c(n,k)*T_k adds a to degrees j+1 through j+n-k-1.
    diff = [0]*n
    for k in range(1, n-1):
        for j, t in enumerate(T[k]):
            a = c[k]*t
            diff[j+1] += a
            diff[j+n-k] -= a
    T.append(list(accumulate(diff[:-1])))
    if n < 9:
        continue

    D = n-2
    H = [0]*(D+1)
    for k in range(1, n+1):
        for j, t in enumerate(T[k]):
            H[j] += c[k]*t
    assert H == H[::-1] and H[0] == factorial(n-1)

    residual = H[:]
    gamma = []
    for j in range(D//2+1):
        a = residual[j]
        gamma.append(a)
        for i in range(D-2*j+1):
            residual[j+i] -= a*comb(D-2*j, i)
    assert not any(residual)
    while gamma[-1] == 0:
        gamma.pop()

    d, vm, v0, vp = certificate(gamma)
    print(n, len(gamma)-1, d, vm, v0, flush=True)
    if n == 9:
        print("G_9 coefficients, constant first:", gamma, flush=True)
    if vm-v0 != d:
        print("CANDIDATE: cycle matroid of the complete graph on", n, "vertices")
        print("H*, constant first:", H)
        print("G, constant first:", gamma)
        print("V(+inf):", vp, "nonreal distinct zeros of G:", d-(vm-vp))
        break
    if monotonic()-start > 120:
        break
```
