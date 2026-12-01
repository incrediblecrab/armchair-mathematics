```python
from math import comb, factorial, gcd
from itertools import accumulate
from time import monotonic

def gammas(N):
    c = [0, 1]
    A = [None, [1]]
    for n in range(2, N + 1):
        c = [u + (n-1)*v for u, v in zip([0]+c, c+[0])]
        d = n-2
        diff = [0]*(d+2)
        h = [0]*(d+1)
        for k in range(1, n):
            gap = n-k
            for j, a in enumerate(A[k]):
                w = c[k]*a
                h[j] += w
                if gap >= 2:
                    diff[j+1] += w
                    diff[j+gap] -= w
        a = list(accumulate(diff))[:-1]
        A.append(a)
        h = [u+v for u, v in zip(h, a)]
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for j in range(d//2+1):
            v = h[j]
            g.append(v)
            for i in range(d-2*j+1):
                h[j+i] -= v*comb(d-2*j, i)
        assert not any(h)
        yield n, g

def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    c = gcd(*f)
    return [a//c for a in f]

def negrem(f, g):
    r = f[:]
    while r and len(r) >= len(g):
        shift = len(r)-len(g)
        u, v = abs(g[-1]), r[-1]*(1 if g[-1]>0 else -1)
        c = gcd(u, v)
        u, v = u//c, v//c
        r = [u*a for a in r]
        for j, b in enumerate(g):
            r[shift+j] -= v*b
        r = primitive(r)
    return [-a for a in r]

def sturm(f):
    f = primitive(f[:])
    seq = [f]
    b = primitive([i*f[i] for i in range(1,len(f))])
    while b:
        a = seq[-1]
        seq.append(b)
        b = negrem(a, b)
    if len(seq[-1]) > 1:
        from sympy import Poly, symbols, ZZ
        t = symbols("t")
        p = Poly.from_list(f[::-1], t, domain=ZZ)
        return sturm([int(a) for a in p.sqf_part().all_coeffs()[::-1]])
    def variations(vals):
        s = [v>0 for v in vals if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (len(f)-1,
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq))

start = monotonic()
last = 0
for n, g in gammas(70):
    if n < 9:
        continue
    if n == 9:
        assert g == [40320,2055688,10985234,7418160]
    deg, vm, v0 = sturm(g)
    if n <= 14 or vm-v0 != deg:
        print("n",n,"Gamma (ascending)",g,"deg(S), V(-inf), V(0)",(deg,vm,v0),flush=True)
    if n % 10 == 0:
        print("checkpoint",n,(deg,vm,v0),"seconds",round(monotonic()-start,2),flush=True)
    if vm-v0 != deg:
        print("FAILURE",n,flush=True)
        break
    assert (deg,vm,v0) == ((n-2)//2,(n-2)//2,0)
    last = n
    if monotonic()-start > 185:
        break
print("Consecutive square-free, all-negative certifications: 9 through",last)
```
