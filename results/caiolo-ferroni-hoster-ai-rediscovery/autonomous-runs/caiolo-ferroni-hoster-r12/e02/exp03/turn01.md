```python
from math import comb
from functools import cache
from collections import Counter
import sympy as sp

t = sp.Symbol("t")
orders = (2, 3, 8, 64, 1024)

@cache
def S(n, b):
    if n < 0 or b < 0 or b > n:
        return 0
    if n == 0:
        return 1
    return S(n - 1, b - 1) + b * S(n - 1, b)

@cache
def empty_zero_count(n, k, b, u):
    # Exactly u of the n-k unmarked elements are singleton blocks.
    return comb(n-k, u) * sum(
        (-1)**j * comb(n-k-u, j) * S(n-u-j, b-u-j)
        for j in range(min(n-k-u, b-u) + 1)
    )

def types(n, k, m, b):
    counts = Counter()
    for u in range(min(n-k, b) + 1):
        counts[b-u] += m**(n-b) * empty_zero_count(n, k, b, u)
    for z in range(1, n-b+1):
        choices = k if z == 1 else comb(n, z)
        counts[b] += choices * S(n-z, b) * m**(n-z-b)
    assert all(v >= 0 for v in counts.values())
    return [(h, v) for h, v in counts.items() if v]

def charpoly(n, k, m):
    if n == 0:
        return [1]
    roots = [1] if n == 1 else [1+j*m for j in range(n-1)] + [(n-1)*(m-1)+k]
    p = [1]
    for a in roots:
        p = [v-a*w for v,w in zip([0]+p, p+[0])]
    return p

def gamma(H):
    d = len(H)-1
    a, g = H.copy(), []
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):
            a[i+j] -= g[-1]*comb(d-2*i,j)
    assert not any(a)
    return g

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(p):
    q = p.sqf_part()
    chain = [q, q.diff()]
    while chain[-1].degree() > 0:
        a, b = chain[-2:]
        rem = -a.prem(b if b.LC() > 0 else -b)
        assert not rem.is_zero
        chain.append(rem.primitive()[1])
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    vz = variations([f.nth(0) for f in chain])
    return int(q.degree()), vm, vz

P, boxes, stats, failures = {}, {}, Counter(), []
for m in orders:
    H, chi = {(0,0): [1]}, {(0,0): [1]}
    for n in range(1,17):
        for k in range(1 if n == 1 else 0, n+1):
            a = [0]*n + [(-1)**n]
            c = charpoly(n,k,m)
            chi[n,k] = c
            check = c.copy()
            for b in range(n):
                d = n-b
                for h, v in types(n,k,m,b):
                    for i, ci in enumerate(chi[b,h]):
                        check[i] += v*ci
                    for i, hi in enumerate(H[b,h]):
                        term = -((-1)**d)*v*hi
                        for j in range(d+1):
                            a[i+j] += term
            assert check == [0]*n+[1], (n,k,m,"zeta*chi")
            assert a.pop() == 0 and a == a[::-1] and a[0] == (-1)**n*c[0]
            H[n,k] = a
            if n < 9:
                continue
            g = gamma(a)
            p = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
            P[n,k,m] = p
            sq, vm, vz = sturm(p)
            stats[n, int(p.degree()), sq, vm, vz] += 1
            if vm-vz != sq or p.nth(0) == 0:
                failures.append((n,k,m,g,sq,vm,vz))
            else:
                boxes[n,k,m] = [ab for ab, mult in p.intervals(eps=sp.Rational(1,10**5))]
    print("finished m =",m,flush=True)

print("rank, degree, square-free degree, V(-inf), V(0): frequency", sorted(stats.items()))
print("deficits", failures)
print("G(9,4,2) ascending:", P[9,4,2].all_coeffs()[::-1])

def separators(keys):
    if any(key not in boxes for key in keys):
        return None
    d = len(boxes[keys[0]])
    sep = []
    for i in range(d-1):
        left = max(boxes[key][i][1] for key in keys)
        right = min(boxes[key][i+1][0] for key in keys)
        if left >= right:
            return None
        den = 1
        while True:
            s = (sp.floor(left*den)+1)/den
            if s < right:
                break
            den *= 2
        sep.append(s)
    for key in keys:
        p = P[key]
        vals = [p.LC()*(-1)**p.degree()] + [p.eval(s) for s in sep] + [p.eval(0)]
        assert all(a*b < 0 for a,b in zip(vals, vals[1:]))
    return sep

for n in range(9,17):
    groups = [[(n,k,m) for k in range(n+1)] for m in orders]
    missing = [m for m,keys in zip(orders,groups) if separators(keys) is None]
    common = separators(sum(groups, []))
    affine = all(P[n,k,m]-P[n,0,m] == k*(P[n,1,m]-P[n,0,m])
                 for m in orders for k in range(n+1))
    print("rank",n,"missing k-separators at",missing,"all-(k,m) separators",common,
          "affine in k",affine)
```
