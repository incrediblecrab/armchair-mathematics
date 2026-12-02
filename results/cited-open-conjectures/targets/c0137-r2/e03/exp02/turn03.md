```python
from math import gcd

# Coefficients in ascending order. No CAS imports or bivariate factoring.
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def exact_monic_quot(a, b):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in reversed(range(len(q))):
        q[i] = a[i + len(b) - 1]
        for j, v in enumerate(b):
            a[i+j] -= q[i] * v
    assert not any(a)
    return q

C = {}
for n in range(1, 61):
    f = [-1] + [0]*(n-1) + [1]
    for j in range(1, n):
        if n % j == 0:
            f = exact_monic_quot(f, C[j])
    C[n] = f

bases = [(a,b) for a in range(2,61) for b in range(a+1,61)
         if gcd(a,b) == 1 and b != 2*a and len(C[a]) == len(C[b]) <= 13]
print("bases:", bases, flush=True)

def rem(a, b, p):
    a = trim(a[:])
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] * inv % p
        for j, v in enumerate(b):
            a[shift+j] = (a[shift+j] - c*v) % p
        trim(a)
    return a

def gcddeg(a, b, p):
    while b:
        a, b = b, rem(a, b, p)
    return len(a)-1

def mul(a, b, h, p):
    if not a or not b:
        return []
    c = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i+j] += v*w
    return rem([v % p for v in c], h, p)

def frobenius(a, h, p):
    v, e = [1], p
    while e:
        if e & 1:
            v = mul(v, a, h, p)
        e >>= 1
        if e:
            a = mul(a, a, h, p)
    return v

def degrees(h, p):
    d = len(h)-1
    deriv = trim([i*h[i] % p for i in range(1,d+1)])
    if gcddeg(h, deriv, p):
        return None
    u, ds = [0,1], []
    for k in range(1,d//2+1):
        u = frobenius(u, h, p)
        v = u[:] + [0]*max(0, 2-len(u))
        v[1] = (v[1]-1) % p
        # gcd(h, Y^(p^k)-Y) contains exactly the factors of degree dividing k.
        new = gcddeg(h, trim(v), p) - sum(j for j in ds if k % j == 0)
        assert new >= 0 and new % k == 0
        ds += [k]*(new//k)
    left = d - sum(ds)
    assert left == 0 or left > d//2
    return ds + ([left] if left else [])

def ev(f,t,p):
    r = 0
    for v in reversed(f):
        r = (r*t+v) % p
    return r

for a,b in bases:
    f,g = C[a],C[b]
    d = len(f)-1
    H = [v+w for v,w in zip(f,g)]
    odd = next(i for i,v in enumerate(H) if v % 2)
    assert H[-1] == 2 and gcd(*H) == 1
    possible = (1 << (d+1))-1
    target = 1 | (1 << d)
    cert = []
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43):
        for t in range(p):
            F,G = ev(f,t,p), ev(g,t,p)
            h = [(G*v+F*w) % p for v,w in zip(f,g)]
            if h[-1] == 0:
                continue
            ds = degrees(h,p)
            if ds is None:
                continue
            mask = 1
            for j in ds:
                mask |= mask << j
            if possible & mask != possible:
                cert.append((p,t,ds))
                possible &= mask
            if possible == target:
                break
        if possible == target:
            break
    print((a,b), "allowed Y-degrees:", [i for i in range(d+1) if possible>>i&1],
          "witnesses (prime,X,degrees):", cert,
          "odd coefficient (index,value):", (odd,H[odd]), flush=True)
```
