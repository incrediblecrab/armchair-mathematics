```python
from collections import Counter
from itertools import combinations
from math import isqrt

def direct(p, base, top):
    assert top and len(set(base)) == len(base) and len(set(top)) == len(top)
    assert len(base) + len(top) == p
    (x, y), (a, b), (c, d) = base[:3]
    det = ((a-x)*(d-y) - (b-y)*(c-x)) % p  # fourth point is at height 1
    assert det != 0
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    horizontal = set()
    for layer in (base, top):
        for (x, y), (a, b) in combinations(layer, 2):
            dx = (a-x) % p
            horizontal.add((1, (b-y)*inv[dx] % p, 0) if dx else (0, 1, 0))
    cross = {((a-x) % p, (b-y) % p, 1) for x, y in base for a, b in top}
    if len(horizontal) + len(cross) <= p:
        print("COUNTEREXAMPLE:", p, base, top, det, sorted(horizontal | cross), flush=True)
    return horizontal, cross, det

def cyclic_field(p):
    n = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    def mul(u, v):
        a, b = u
        c, d = v
        return ((a*c+n*b*d) % p, (a*d+b*c) % p)
    def power(u, k):
        v = (1, 0)
        while k:
            if k & 1:
                v = mul(v, u)
            u = mul(u, u)
            k //= 2
        return v
    unit = [(a, b) for a in range(p) for b in range(p)
            if (a*a-n*b*b) % p == 1]
    H = sorted({mul(u, u) for u in unit})
    assert len(unit) == p+1 and len(H) == (p+1)//2
    return n, H, power

cases = [0, 0]
print("p | reflected minimum D,k | cyclic minimum D,lambda,B,E")
for p in range(5, 128, 2):
    if any(p % d == 0 for d in range(2, isqrt(p)+1)):
        continue
    m = (p+1)//2
    reflected, cyclic = [], []
    for k in range(1, m):
        r = p-k
        base = [(a, a*a % p) for a in range(r)]
        top = [(-b % p, -b*b % p) for b in range(k)]
        h, c, det = direct(p, base, top)
        assert (len(h), len(c)) == (min(p, 2*r-3), r*k-k*(k-1)//2), (p, k)
        reflected.append((len(h)+len(c), k))
        cases[0] += 1
        if (p, k) == (5, 2):
            print("reflected certificate: p,k,base,top,det,directions",
                  p, k, base, top, det, sorted(h | c))

    n, H, power = cyclic_field(p)
    for lam in range(1, p):
        top = [(lam*a % p, lam*b % p) for a, b in H if (a, b) != (1, 0)]
        h, c, det = direct(p, H, top)
        keys = Counter(power(((lam-a) % p, -b % p), m)
                       for a, b in H if (a, b) != (lam, 0))
        B, E = len(keys), sum(v == 1 for v in keys.values())
        vertical = int((lam, 0) in H)
        assert (len(h), len(c)) == (m, m*B-E+vertical), (p, lam)
        cyclic.append((len(h)+len(c), lam, B, E))
        cases[1] += 1
        if (p, lam) == (5, 4):
            print("cyclic certificate: p,n,lambda,H,top,det,keys,directions",
                  p, n, lam, H, top, det, sorted(keys.items()), sorted(h | c))
    print(p, min(reflected), min(cyclic))
print("parameter cases agreeing with both horizontal and cross counts:", cases)
```
