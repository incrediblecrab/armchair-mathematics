```python
from fractions import Fraction as F
from functools import cache
from math import prod

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    return prod(2**(n-j)-1 for j in range(k)) // prod(2**j-1 for j in range(1, k+1))

def gl(r):
    return prod(2**r - 2**j for j in range(r))

def sp(s):
    return 2**(s*s) * prod(4**j-1 for j in range(1, s+1))

def orth(s, e):
    if s == 0:
        assert e == 1
        return 1
    return 2 * 2**(s*(s-1)) * (2**s-e) * prod(4**j-1 for j in range(1, s))

@cache
def singular_counts(s, e, k):
    # Quotient by the k-dimensional radical on which Q vanishes.
    # e=0: the quotient has an additional nonsingular radical line.
    base = [1]
    for b in range(s):
        u = s-b
        choices = 4**u-1 if e == 0 else (2**u-e)*(2**(u-1)+e)
        num, rem = divmod(base[-1]*choices, 2**(b+1)-1)
        assert rem == 0
        base.append(num)
    counts = [0]*(k+s+1)
    for j in range(k+1):
        for b, n in enumerate(base):
            counts[j+b] += gaussian(k, j)*n*2**((k-j)*b)
    return counts

def types(m):
    # Ambient minus space. Polar radical has dimension r, polar rank 2s.
    for s in range(m+1):
        for r in range(m-s+1):
            for e in (1, -1):
                if (s == 0 and e == -1) or r > m-s-int(e == 1):
                    continue
                yield 2*s+r, orth(s,e)*gl(r)*2**(2*s*r), singular_counts(s,e,r)
            if r:
                k = r-1
                yield 2*s+r, sp(s)*gl(k)*2**(k+2*s*k), singular_counts(s,0,k)

def delta(m):
    # p[i] = P_{O^-}(the whole fixed space is totally singular of dimension i).
    p = [F(0)]*(2*m+1)
    for t, aut, counts in types(m):
        for i, n in enumerate(counts):
            d = t-i
            p[i] += F(n*(-1)**d * 2**(d*(d-1)//2), aut)
    assert all(v >= 0 for v in p) and sum(p) <= 1
    answer = sum(v / 2**i for i, v in enumerate(p))
    assert (answer*sp(m)).denominator == 1
    return answer

target = F(89,325)
for m in (3,4,8,16):
    x = delta(m)
    if m == 3:
        assert x == F(3355,10368), x
    print(f"m={m} degree={2**(m-1)*(2**m+1)} delta={x} approx={float(x):.12f} below={x<target}")

# Attempt to exclude ALL m >= 4, not merely the tested ranks.
# X=|Fix_V(h)| and L=number of nonzero singular vectors fixed by h in O^-.
# Tuples of length <=3 span t<=3; every quadratic type embeds for m>=4.
# A nonsingular transvection fixing the tuple pairs its stabilizer across
# even/odd fixed-space dimensions. Thus both conditional moments equal
# the unconditional tuple-orbit counts.
def EX(j):
    return sum(gaussian(j,t)*2**(t*(t+1)//2) for t in range(j+1))

def ELX(j):
    return sum((gaussian(j+1,t)-gaussian(j,t))*2**(t*(t+1)//2-1)
               for t in range(1,j+2))

# Even dimension: minorize 1_{X=1} by (4-X)(16-X)(64-X)/(3*15*63).
# Odd dimension: minorize (1/2)*1_{X=2}*L by L*(8-X)/12.
even = F(4096*EX(0)-1344*EX(1)+84*EX(2)-EX(3), 3*15*63)
odd = F(8*ELX(0)-ELX(1), 12)
bound = (even+odd)/2
print("conditional moments:", [EX(j) for j in range(4)], [ELX(j) for j in range(2)])
print("uniform m>=4: even lower =", even, "odd lower =", odd,
      "combined =", bound, "excess over target =", bound-target)
assert bound > target
```
