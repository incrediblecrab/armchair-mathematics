```python
from itertools import product, combinations
from math import gcd, isqrt, prod
from functools import reduce
from shutil import which
from sympy import factorint

print("Optional exact backends:", {s: which(s) for s in ("magma", "sage", "gp")})
print("Benchmark:", [(n, isqrt(1+24*n)) for n in range(55)
                     if isqrt(1+24*n)**2 == 1+24*n])

cases = {}
for j, k in product(range(1, 4), range(3)):
    outside = [frozenset(range(s)) | frozenset(range(s+51, 55)) for s in range(5)]
    misses = {j, 51+k}
    if not all(len(misses & o) <= 1 for o in outside):
        continue
    I = tuple(sorted((set(range(4)) | set(range(51, 55))) - misses))
    R = tuple(54-d for d in reversed(I))
    cases.setdefault(min(I, R), []).append((j, k))
print("Reflection classes:", cases)

def insert(basis, x):
    while x:
        i = x.bit_length()-1
        if i not in basis:
            basis[i] = x
            return True
        x ^= basis[i]
    return False

def vp(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n

def cl(n, p):
    if p == 0:
        return int(n < 0)
    v, u = vp(n, p)
    if p == 2:
        return (v & 1) | ({1:0, 3:6, 5:4, 7:2}[u % 8])
    return (v & 1) | (2 * int(pow(u % p, (p-1)//2, p) != 1))

def pair(a, b, p):
    if p == 0:
        return a & b
    v, w = a & 1, b & 1
    s, t = (a >> 1) & 1, (b >> 1) & 1
    if p == 2:
        return (s*t + v*(b >> 2) + w*(a >> 2)) & 1
    return (v*t + w*s + v*w*((p-1)//2)) & 1

def branch(E, i):
    return [E[i]-v if j != i else prod(E[i]-w for w in E if w != E[i])
            for j, v in enumerate(E)]

for I, jk in cases.items():
    # y^2=prod(1+d*t), X=c*t, Y=c^2*y -> Y^2=prod(X+c/d).
    D = I[1:]
    c = prod(D)
    roots = [-c//d for d in D]
    delta = reduce(gcd, (r-roots[0] for r in roots))
    scale = prod(p**(int(e)//2) for p,e in factorint(delta).items())
    E = [(r-roots[0])//scale**2 for r in roots]
    S = sorted({2} | {int(p) for u,v in combinations(E,2) for p in factorint(abs(u-v))})
    G = [-1]+S
    constraints = {}
    local_dims = []
    for p in [0]+S:
        width = 1 if p == 0 else (3 if p == 2 else 2)
        want = 2 if not p else (6 if p == 2 else 4)
        local = {}
        def add(vec):
            assert reduce(int.__xor__, vec) == 0
            insert(local, sum(a << (width*i) for i,a in enumerate(vec)))
        for i in range(5):
            add([cl(n,p) for n in branch(E,i)])
        if p and len(local) < want:
            maxv = max(vp(u-v,p)[0] for u,v in combinations(E,2))
            units = [u for u in range(1,65 if p == 2 else 2*p+1) if u % p]
            for r,h in product(E,range(-3,maxv+6)):
                den, mult = p**max(0,-h), p**max(0,h)
                for u in units:
                    nums = [(r-e)*den+u*mult for e in E]
                    if not all(nums):
                        continue
                    v = [cl(n,p)^cl(den,p) for n in nums]
                    if reduce(int.__xor__, v) == 0:
                        add(v)
                    if len(local) == want:
                        break
                if len(local) == want:
                    break
        assert len(local) <= want
        local_dims.append((p,len(local),want))
        # The local Kummer image is isotropic for the product Hilbert pairing.
        # Using only realized local classes is safe even if their span is incomplete.
        for z in local.values():
            v = [(z >> (width*i)) & ((1<<width)-1) for i in range(5)]
            row = sum(pair(cl(g,p),v[i]^v[4],p) << (i*len(G)+j)
                      for i in range(4) for j,g in enumerate(G))
            insert(constraints, row)
    nvars = 4*len(G)
    print("\nI =", I, "cases =", jk, "monic roots =", E)
    print("local Kummer dimensions (place, obtained, full):", local_dims)
    print("rank upper bound:", nvars, "-",len(constraints),"- 4 =",
          nvars-len(constraints)-4)

    # In the sextic chart x=1/t=u/v, check W^2=prod(u+d*v).
    # Include negative x: reflection acts by x -> -54-x.
    pts, hits = [], []
    H = 300
    for v in range(1,H+1):
        for u in range(-H,H+1):
            if gcd(u,v) != 1:
                continue
            terms = [u+d*v for d in I]
            f = prod(terms)
            if f <= 0 or isqrt(f)**2 != f:
                continue
            pts.append((u,v))
            if all(u*z >= 0 and isqrt(u*z)**2 == u*z for z in terms):
                hits.append((u,v))
    print("nonbranch affine product-square x, height <= 300:", pts)
    print("of these, simultaneous square ratios:", hits)
```
