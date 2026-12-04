```python
from fractions import Fraction as Q
from math import comb

# Coefficients in ascending powers. The same constructor works in z and in t=z-h.
def mul(p, u, v):  # multiply by u+v*t
    out = [0] * (len(p) + 1)
    for i, c in enumerate(p):
        out[i] += u*c
        out[i+1] += v*c
    return out

def poly(d, q, h, k=None):
    p = [1]
    if k is not None:
        full, g = [1], [1]
        for i in range(1, k):
            s = q**i
            full = mul(full, s*h, s)
            g = mul(g, s*h-1, s)
        p = [u-v for u,v in zip(full, g)]
        assert p.pop() == 0
    for i in range(1 if k is None else k, d+1):
        s = q**i
        p = mul(p, s*h-1, s)
    return p

def moments(x, h, d):
    raw = [Q(1)]
    for j in range(1, d+1):
        raw.append(raw[-1]*(x+j-1)/j)
    shifted = [sum(comb(j,i)*(-h)**(j-i)*raw[i] for i in range(j+1))
               for j in range(d+1)]
    for j in range(1, d):
        assert (j+1)*shifted[j+1] == ((x-h+j*(1-2*h))*shifted[j]
                                       + j*h*(1-h)*shifted[j-1])
    assert min(shifted) >= 0
    return raw, shifted

def score(d, q, m, k=None):
    h, x = Q(1,q), Q(m,q)
    p, c = poly(d,q,0,k), poly(d,q,h,k)
    raw, shifted = moments(x,h,len(p)-1)
    assert min(c) >= 0
    ans = sum(a*b for a,b in zip(p,raw))
    assert ans == sum(a*b for a,b in zip(c,shifted))
    assert ans.denominator == 1
    return int(ans)

pg = {(d,q,m): score(d,q,m) for q in (2,3,4,5,7,8,9)
      for d in range(1,13) for m in range(1,2*q+2)}
tr = {(d,k): score(d,2,1,k) for d in range(1,14) for k in range(2,d+2)}

# Independent paper check in rank three: beta=(n-1)*alpha-q*sum_H x_H.
for (d,q,m), s in pg.items():
    if d == 2:
        n = q*q+q+1
        assert s == comb(m*(q+1)-1,2) - n*comb(m,2)

for name, data in [('PG (d,q,m)',pg), ('binary principal truncation (parent d,k)',tr)]:
    print(name, 'cases:', len(data), 'min/max:', (min(data.values()), max(data.values())))
    print('zero parameters:', [key for key,v in data.items() if not v])
print('PG(d,2), m=1, d=1..8:', [pg[d,2,1] for d in range(1,9)])
print('binary truncations, parent d=5, k=2..6:', [tr[5,k] for k in range(2,7)])
```
