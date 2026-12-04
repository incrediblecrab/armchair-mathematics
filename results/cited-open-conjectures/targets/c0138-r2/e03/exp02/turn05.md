```python
from math import gcd, isqrt
import numpy as np
from sympy import integer_nthroot, factorint

# A primitive Gaussian representation w=x^2+y^2, 0<y<x, gives the
# conjugate roots +/-x/y mod w. These pairs give every root exactly once:
# choose one conjugate Gaussian prime above each rational prime dividing w.
W = 400_000_000
OLD = 10_000_000
top_cap = int(integer_nthroot(W**3, 5)[0])
rows = [[0]*5 for _ in range(2)]
hits = []
largest_J = (0,)

def small_core(n, cap):
    # Return the minimum e<=cap with n=e*b^4 and b odd, or None.
    twos = n & -n
    t = n//twos
    cap //= twos
    if cap > 1_000_000:
        b = 1
        for l, v in factorint(t).items():
            b *= int(l)**(int(v)//4)
        e = t//b**4
        return (twos*e, b) if e <= cap else None
    for e in range(t % 16, min(t, cap)+1, 16):
        if t % e == 0:
            b = isqrt(isqrt(t//e))
            if b**4*e == t:
                return twos*e, b
    return None

def check(w, p):
    global largest_J
    assert (p*p+1) % w**4 == 0
    if p**5 >= w**18:
        return
    row = rows[w > OLD]
    row[1] += 1
    # j=(p^2-1)/(uv)^4. R^4 < w^36/(j^9*p^10).
    J = int(integer_nthroot((w**36-1)//p**10, 9)[0])
    largest_J = max(largest_J, (J,w,p))
    # Also use the exact bound before doing either cofactor search.
    n = p*p+1
    J = int(integer_nthroot((w**36*(n-2)**5-1)//(p**12*n**4), 9)[0])
    if not J:
        return
    row[2] += 1
    for sgn in (-1, 1):
        a = small_core(p+sgn, isqrt(J))
        if a is None:
            continue
        row[3] += 1
        e, b = a
        other = small_core(p-sgn, J//e)
        if other is None:
            return  # maximal b already used: the product of the cores exceeds J
        f, c = other
        u, v = (b,c) if sgn == -1 else (c,b)
        q = u*v*w
        k, rem = divmod(p**4-1, q**4)
        assert not rem and k >= 2 and gcd(p, k*q) == 1
        P = p*k*q
        assert q**9 > p**3*(p**4-1) and (p**4-1)**2 > P**3
        row[4] += 1
        hits.append((p,q,k,u,v,w,(p**4-1)**2,P**3))
        return

def invs(xs, y):
    return np.fromiter((pow(-a, -1, y) if gcd(a,y)==1 else -1
                        for a in xs), dtype=np.int64, count=len(xs))

def digit(c, r, w):
    # Hensel digit for p^2+1: -1/(2*r) = r/2 modulo w.
    t = ((c % w)*r) % w
    return (t + (t & 1)*w)//2

for y in range(1, isqrt(W//2)+1):
    xs = range(y+1, isqrt(W-y*y)+1, 2)
    if not xs:
        continue
    x = np.arange(xs.start, xs.stop, 2, dtype=np.int64)
    t = invs(range(y),y)[x % y] if len(xs)>y else invs(xs,y)
    ok = t >= 0
    x, t = x[ok], t[ok]
    w = x*x+y*y
    old = int(np.count_nonzero(w<=OLD))
    rows[0][0] += 2*old
    rows[1][0] += 2*(len(w)-old)
    r = (x+t*w)//y
    # Lift in base w. All array intermediates are < 4*W^2 < 2^63.
    c1 = (r*r+1)//w
    d1 = digit(c1,r,w)
    c2 = (c1+2*r*d1)//w + d1*d1
    d2 = digit(c2,r,w)
    c3mod = ((c2+2*r*d2)//w + 2*d1*d2) % w
    d3 = digit(c3mod,r,w)
    # A hit needs p < w^(18/5), hence its top digit is <= top_cap.
    # Digits of the negative root above the units digit are w-1-d_i.
    for j in np.flatnonzero(np.minimum(d3, w-1-d3) <= top_cap):
        m, a, b, c, d = (int(t[j]) for t in (w,r,d1,d2,d3))
        p = a+m*(b+m*(c+m*d))
        if d <= top_cap:
            check(m,p)
        if m-1-d <= top_cap:
            check(m,m**4-p)

print("bands [2,10^7], (10^7,4*10^8]; roots, coarse, exact J>=1, small core, hits:", rows)
assert rows[0][:2] == [3183158,10489]
print("largest coarse (J,w,p):",largest_J)
print("hits:", hits)
if not hits:
    print("combined q exclusion through:", W*10_000_000)
    print("combined p exclusion through:", isqrt(32_000_001*(W+1)**4-2))
```
