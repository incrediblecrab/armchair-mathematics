```python
from bisect import bisect_right
from collections import defaultdict
from math import gcd, isqrt
from sympy import factorint

def R(q):
    result = 1
    for p, e in factorint(q).items():
        result *= (2 if p != 2 else 1 << min(e - 1, 2))
    return result

benchmark = [(n, isqrt(1 + 24*n)) for n in range(58)
             if isqrt(1 + 24*n)**2 == 1 + 24*n]
print("benchmark (index,root), including first term outside N=57:", benchmark)
print("antipodal constants:", 2*56, (4*56)**2, "required root count:", 1 << (26-1).bit_length())

B = 840
zmax = 0
while 16*(zmax + 1)**3 < 18**3*B:
    zmax += 1
zs = [z for z in range(2, zmax + 1)
      if len(factorint(z)) == 1 and min(factorint(z)) > 7]
print("prime-power cutoff:", zmax, (16*zmax**3, 18**3*B, 16*(zmax+1)**3))
print("admissible p^e, p>7:", zs)

def exact_scan(q):
    classes = defaultdict(list)
    for x in range(1, q):
        if gcd(x, q) == 1:
            classes[x*x % q].append(x)
    count = R(q)
    assert count >= 13 and q > 56
    best57 = 0
    best13 = None
    for roots in classes.values():
        assert len(roots) == count
        xs = roots + [x + q for x in roots]
        for k, x in enumerate(roots):
            # A 57-term window has root diameter < q. Translating all
            # roots back one period, when possible, never increases span.
            stop = bisect_right(xs, isqrt(x*x + 56*q), lo=k)
            best57 = max(best57, stop - k)
            y = xs[k+12]
            span, rem = divmod(y*y - x*x, q)
            assert rem == 0
            if best13 is None or span < best13[0]:
                best13 = (span, tuple(xs[k:k+13]))
    return len(classes), count, best57, best13

q0 = 77*37*41
c, r, m, (s, _) = exact_scan(q0)
print("77*37*41 sample (q,unit square classes,R,max57,min13span):", (q0,c,r,m,s))
closest = None
print("840-family rows: z,q,unit square classes,R,max57,min13span")
for z in zs:
    q = B*z
    c, r, m, (s, xs) = exact_scan(q)
    print(z, q, c, r, m, s)
    if closest is None or s < closest[0]:
        closest = (s, q, xs)
s, q, xs = closest
a = xs[0]**2
indices = tuple((x*x-a)//q for x in xs)
assert all(a+q*i == x*x for i,x in zip(indices,xs))
print("closest 840-family 13-root certificate (span,q,a,indices,roots):",
      (s,q,a,indices,xs))
```
