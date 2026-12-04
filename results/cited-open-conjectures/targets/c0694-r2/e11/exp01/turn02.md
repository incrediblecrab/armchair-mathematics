```python
from collections import Counter
from functools import lru_cache
from math import factorial, prod

def parts(n, bound=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if bound is None else bound), 0, -1):
        for tail in parts(n-a, a):
            yield (a,) + tail

def sylow_types(depth):
    if depth == 0:
        return Counter({(1,): 1})
    c = sylow_types(depth-1)
    out = Counter()
    for x, nx in c.items():
        for y, ny in c.items():
            out[tuple(sorted(x+y, reverse=True))] += nx*ny
        out[tuple(2*i for i in x)] += nx*sum(c.values())
    return out

@lru_cache(None)
def char(lam, mu):
    if not mu:
        return int(not lam)
    b = tuple(a+len(lam)-1-i for i, a in enumerate(lam))
    k = mu[0]
    v = 0
    for i, x in enumerate(b):
        y = x-k
        if y < 0 or y in b:
            continue
        d = sorted(b[:i]+b[i+1:]+(y,), reverse=True)
        nu = tuple(w for j,z in enumerate(d) if (w := z-len(d)+1+j))
        v += (-1)**sum(y < z < x for z in b)*char(nu, mu[1:])
    return v

def core(lam, p):
    b = [v+len(lam)-1-i for i,v in enumerate(lam)]
    d = sorted((r+p*j for r in range(p)
                for j in range(sum(x%p == r for x in b))), reverse=True)
    return tuple(w for i,x in enumerate(d) if (w := x-len(d)+1+i))

def james(lam, p):
    for a,b in zip(lam, lam[1:]):
        q = p
        while q <= b:
            q *= p
        if (a+1) % q:
            return False
    return True

ht = sylow_types(4)
order = sum(ht.values())
assert order == 32768
spec = Counter()
zero = []
for lam in parts(16):
    mult, rem = divmod(sum(v*char(lam,mu) for mu,v in ht.items()), order)
    assert rem == 0 and mult >= 0
    if not mult:
        continue
    eigen = sum(a*(a-1)//2-i*a for i,a in enumerate(lam))
    spec[eigen] += mult**2
    if eigen == 0:
        zero.append((lam, mult))
        print("zero component:", lam, "H-multiplicity:", mult,
              "Specht dimension:", char(lam,(1,)*16),
              "cores (3,5):", [core(lam,p) for p in (3,5)],
              "James (3,5):", [james(lam,p) for p in (3,5)])
assert sum(spec.values()) == 40384
print("rational nullity:", spec[0], "rank:", 40384-spec[0],
      "distinct eigenvalues:", len(spec), "spectrum:", sorted(spec.items()))
```

