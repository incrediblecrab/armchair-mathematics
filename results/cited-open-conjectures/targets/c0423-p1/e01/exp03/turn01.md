```python
from collections import Counter
from itertools import chain
from math import isqrt
from sympy import primerange

step = 1_067_220
bound = isqrt(22 + step * 1100)
primes = list(primerange(2, bound + 1))
roots = {a*a: a for a in range(bound + 1)}

def factors(m):
    result = {}
    for p in primes:
        if p*p > m:
            break
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            result[p] = e
    if m > 1:
        result[m] = 1
    return result

def obstruction(m):
    for p in (3, 7, 11):
        a, e = m, 0
        while a % p == 0:
            a //= p
            e += 1
        if e % 2:
            return p, e
    return next(((p, e) for p, e in factors(m).items()
                 if p % 4 == 3 and e % 2), None)

def witness(k, t, w, m):
    u = next(a for a in range(isqrt(m // 2) + 1) if m - a*a in roots)
    v = roots[m - u*u]
    if u % 2 == 0:
        u, v = v, u
    u = u if u % 5 == 1 else -u
    v = v if v % 5 == 1 else -v
    assert u*u + v*v + 25*w*w == t
    U, Y, Z = u-1, v+5*w-1, v-5*w-1
    assert U % 10 == Y % 10 == Z % 10 == 0
    x, y, z = U//10, Y//10, Z//10
    n = 1 + 53_361*k
    assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == n
    return k, n, t, (u, v, w), (x, y, z)

squarefree = 0
hist = Counter()
examples = {}
survivors = []
for k in range(100, 1101):
    t = 22 + step*k
    if any(e > 1 for e in factors(t).values()):
        continue
    squarefree += 1
    limit = isqrt(t)//5
    blocked = {}
    for w in chain((6,), (a for a in range(limit + 1) if a != 6)):
        m = t - 25*w*w
        assert m > 0
        bad = obstruction(m)
        if bad is None:
            row = witness(k, t, w, m)
            hist[w] += 1
            examples.setdefault(w, row)
            break
        blocked[w] = bad
    else:
        assert set(blocked) == set(range(limit + 1))
        for w, (q, e) in blocked.items():
            m = t - 25*w*w
            assert q % 4 == 3 and e % 2 and m % q**e == 0 and m % q**(e+1) != 0
        survivors.append(k)
        print("COUNTEREXAMPLE k,n,t:", k, 1 + 53_361*k, t)
        print("certificate (q,e) indexed by w:", [blocked[w] for w in range(limit + 1)])

assert sum(hist.values()) + len(survivors) == squarefree
print("total, nonsquarefree, squarefree, represented, survivors:",
      1001, 1001-squarefree, squarefree, sum(hist.values()), survivors)
print("first successful w and number of k (6 tested first, then ascending):", sorted(hist.items()))
if hist:
    print("example at largest successful w (k,n,t,(u,v,w),(x,y,z)):", examples[max(hist)])
```
