```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

# W(k,d) = 24^g (2g+n-1)! [x^d] (sum x)^k F_{g,n}.
# Use the connected Liu-Xu recursion, independently of the proposed critical flow.
@cache
def W(k, d):
    n = len(d)
    deg = sum(d)
    z = deg - k - n + 3
    if z < 0 or z % 3:
        return 0
    g = z // 3
    m = 2*g + n - 1
    if g == 0:
        return factorial(n-1) * factorial(deg) // prod(factorial(i) for i in d)
    if n == 1:
        return factorial(2*g) // factorial(g)

    def lowered(a, i):
        # i is the first occurrence of a positive exponent in sorted tuple a.
        return a[:i] + (a[i]-1,) + a[i+1:]

    def remove_one(a, power):
        total = 0
        for i, t in enumerate(a):
            if t and (i == 0 or a[i-1] != t):
                total += a.count(t) * W(power, lowered(a, i))
        return total

    if k:
        return remove_one(d, k-1)
    if d[0] == 0:
        return m * remove_one(d[1:], 0)
    if d[0] == 1:
        return m * (2*g+n-3) * W(0, d[1:])

    small, tail = d[:-1], d[-1]+1
    target = small + (tail,)
    value = 2*(m-1) * W(4, target)
    counts = tuple(Counter(small).items())
    for js in product(*(range(c+1) for t,c in counts)):
        ni = sum(js)
        if not ni:
            continue
        di = sum(t*j for (t,c),j in zip(counts, js))
        zg = di-ni+1  # [x^I] (sum_I x)^2 F_{h,I}
        if zg < 0 or zg % 3 or zg//3 > g:
            continue
        h = zg//3
        I = tuple(t for (t,c),j in zip(counts,js) for _ in range(j))
        J = tuple(t for (t,c),j in zip(counts,js) for _ in range(c-j)) + (tail,)
        ways = prod(comb(c,j) for (t,c),j in zip(counts,js))
        value += ways * comb(m-1,2*h+ni-1) * W(2,I) * W(2,J)
    # Isolate the coefficient coming from multiplication by the tail variable.
    for i,t in enumerate(small):
        if i == 0 or small[i-1] != t:
            value -= small.count(t) * W(0, lowered(small,i)+(tail,))
    return value

def integral(d):
    d = tuple(sorted(d))
    z = sum(d)-len(d)+3
    assert z >= 0 and z % 3 == 0
    g = z//3
    return Fraction(W(0,d), 24**g * factorial(2*g+len(d)-1))

assert integral((2,3)) == Fraction(29,5760)
assert integral((3,)*7+(50,)) == Fraction(
    4631805221679204977743019537, 23132067346139361125046638165397229094830080000000)

def vp(x,p):
    assert x
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

for p, qmax in [(5,26),(7,8),(11,4),(13,3),(17,2),(19,2)]:
    W.cache_clear()
    s = (p-1)//2
    A = prod(range(1,p+1,2))
    hits = 0
    for q in range(qmax+1):
        for r in range(s):
            g = s*q+r
            if g < 2:
                continue
            b = p*q+3*r-2
            d = (s,)*q+(b,)
            assert min(d) >= 2 and sum(d) == 3*g-3+len(d)
            I = integral(d)
            v = vp(I.numerator,p)-vp(I.denominator,p)
            Y = A**q * I
            obs = (Y.numerator * pow(Y.denominator,-1,p)) % p if Y.denominator % p else None
            expected = pow(24**r*factorial(r),-1,p)
            if (v,obs) != (-q,expected):
                print("MISMATCH",p,g,q,r,b,I,v,obs,expected,flush=True)
                raise SystemExit
            hits += 1
            if (p,q,r) in {(5,25,1),(7,7,2),(11,4,4)}:
                print("certificate (p,g,q,r,b,I,v,A^q I mod p):",
                      p,g,q,r,b,I,v,obs,flush=True)
    print("p",p,"q=0..",qmax,"all r; eligible cases =",hits,
          "residues by r =", [pow(24**r*factorial(r),-1,p) for r in range(s)],
          flush=True)
```
