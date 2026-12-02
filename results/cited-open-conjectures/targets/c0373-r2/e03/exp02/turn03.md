```python
from fractions import Fraction
from itertools import chain

D = 10**12

def ceildiv(a, b):
    return -(-a // b)

def exp_minus_bounds(x):
    term = total = Fraction(1)
    for i in range(1, 97):
        term *= -x / i
        total += term
    return total - term*x/97, total

limits = [exp_minus_bounds(Fraction(1, 2)), exp_minus_bounds(Fraction(1))]

def test(p):
    m = 1 << p
    n = m*m
    Q = 1 << (p*(p+1)//2 + 5*p + 200)

    # P_{n,k} = binom(n,d)^2 d! S(d), d=n-k.
    # Bound S without constructing the factorial or summing 2^p terms.
    def normalized(d):
        k = n-d
        assert 0 < 2*d < k
        tl = tu = sl = su = Q
        for h in range(d):
            a = (2*k+2*h)*(2*k+2*h+1)*(d-h)
            b = (h+1)*(2*k+h)*(k+h+1)**2
            # The term ratio is <= 2*d/(k*(h+1)) < 1 throughout.
            tl, tu = tl*a//b, ceildiv(tu*a, b)
            if tu <= 2:
                return (sl-tu, su) if h%2 == 0 else (sl, su+tu)
            if h%2 == 0:
                sl, su = sl-tu, su-tl
            else:
                sl, su = sl+tl, su+tu
        return sl, su

    s = [normalized(d) for d in range(m-p-1, m+p+2)]
    assert all(0 < l <= u for l,u in s)
    q = []
    for d, (l,u), (a,b), (r,v) in zip(range(m-p,m+p+1), s, s[1:], s[2:]):
        k = n-d
        num, den = Q*d*k*k, (d+1)*(k+1)**2
        q.append((num*l*r//(den*b*b), ceildiv(num*u*v, den*a*a)))

    def advance(left, center, right):
        a,b = center
        l,u = left
        r,v = right
        return (a*a*(Q-u)*(Q-v)//(Q*(Q-a)**2),
                ceildiv(b*b*(Q-l)*(Q-r), Q*(Q-b)**2))

    floors, slopes = [], []
    for j in range(p+1):
        assert all(0 < l <= u < Q for l,u in q), (p,j,"sign")
        if j < p:
            assert all(8*l > 3*Q for l,u in q), (p,j,"early crossing")
        else:
            assert 8*q[0][1] < 3*Q, (p,"no crossing")
        if j >= p-1:
            l,u = q[len(q)//2]
            assert D*l//Q == D*u//Q
            floors.append(D*l//Q)
            el,eu = limits[j-(p-1)]
            low = D*m*(el-Fraction(u,Q))
            high = D*m*(eu-Fraction(l,Q))
            assert low//1 == high//1
            slopes.append(low//1)
        if j < p:
            q = [advance(a,b,c) for a,b,c in zip(q,q[1:],q[2:])]
    return floors + slopes

print("p | floors at scale 10^12: q[p-1], q[p], m*(exp(-1/2)-q[p-1]), m*(exp(-1)-q[p])", flush=True)
for p in chain(range(12,65), (96,128)):
    result = test(p)
    if p in (12,16,24,32,48,64,96,128):
        print(p, *result, flush=True)
print("All p=12..64,96,128 passed: positive stencils; first central crossing at p.")
```
