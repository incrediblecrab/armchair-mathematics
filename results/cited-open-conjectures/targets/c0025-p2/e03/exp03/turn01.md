```python
from fractions import Fraction
from functools import cache
from math import prod

@cache
def gl(q, n):
    return prod(q**n - q**i for i in range(n))

@cache
def sp(q, a):
    return q**(a*a) * prod(q**(2*i) - 1 for i in range(1, a+1))

@cache
def orth(q, a, sign):
    if a == 0:
        assert sign == 1
        return 1
    return 2 * q**(a*(a-1)) * (q**a-sign) * prod(
        q**(2*i)-1 for i in range(1, a))

@cache
def gaussian(q, n, k):
    if not 0 <= k <= n:
        return 0
    return prod(q**(n-i)-1 for i in range(k)) // prod(
        q**i-1 for i in range(1, k+1))

@cache
def base_singular(q, a, sign, t):
    if not 0 <= t <= a:
        return 0
    # sign 0: a parabolic space, with one nonsingular radical line.
    if sign == 0:
        numer = prod(q**(2*(a-i))-1 for i in range(t))
    else:
        numer = prod((q**(a-i)-sign)*(q**(a-i-1)+sign) for i in range(t))
    denom = prod(q**i-1 for i in range(1, t+1))
    assert numer % denom == 0
    return numer // denom

def delta(m, q):
    H = orth(q, m, 1)
    n = [0]*(m+1)
    for a in range(m+1):
        for r in range(m-a+1):
            d = 2*a+r
            for sign in (1, -1, 0):
                if sign == -1 and (a == 0 or a+r == m):
                    continue
                if sign == 0 and r == 0:
                    continue
                if sign == 0:
                    l = r-1
                    aut = sp(q,a)*gl(q,l)*q**((2*a+1)*l)
                else:
                    l = r
                    aut = orth(q,a,sign)*gl(q,r)*q**(2*a*r)
                assert H % aut == 0
                for j in range(min(m, a+l)+1):
                    Nj = sum(gaussian(q,l,i)*q**((j-i)*(l-i))
                             *base_singular(q,a,sign,j-i)
                             for i in range(max(0,j-a), min(l,j)+1))
                    k = d-j
                    n[j] += (H//aut)*Nj*(-1)**k*q**(k*(k-1)//2)
    assert min(n) >= 0 and sum(n) <= H
    p = sum(Fraction(c, H*q**j) for j,c in enumerate(n))
    assert (p*sp(q,m)).denominator == 1
    return p, n

target = Fraction(89,325)
seeds = ((3,4), (7,2))
results = {}
for m,q in seeds:
    p,n = delta(m,q)
    results[m,q] = p
    print("seed (m,q)", (m,q), "degree", q**m*(q**m-1)//2,
          "delta", p, "gap", p-target)
    print("  |O+|", orth(q,m,1), "counts by totally singular fixed dimension", n)

for q in (2,4,8,16,32,64):
    ranks = range(7 if q == 2 else 3, 15)
    for m in ranks:
        if (m,q) not in results:
            results[m,q] = delta(m,q)[0]
    lo = min(ranks, key=lambda m: results[m,q])
    hi = max(ranks, key=lambda m: results[m,q])
    print("q", q, "ranks", (ranks.start,ranks.stop-1),
          "min at", lo, float(results[lo,q]), "max at", hi, float(results[hi,q]),
          "all strictly above target:", all(results[m,q] > target for m in ranks))

# Rank-independent lower certificate for q=2, m>=4:
# In the even Dickson coset use the cubic minorant of 1_{dim F=0}
# in z=2^dim F with roots 4,16,64. In the odd coset retain singular
# fixed lines, subtracting flags (singular line < fixed plane)/3.
moments = [sum(gaussian(2,k,r)*2**(r*(r+1)//2) for r in range(k+1))
           for k in range(4)]
even0 = Fraction(sum(c*v for c,v in zip((4096,-1344,84,-1),moments)),
                 3*15*63)
odd_singular1 = 1-Fraction(2,3)
binary_bound = even0/2 + odd_singular1/4
large_field_bound = (1-Fraction(4,4**2-1))/2
print("binary moments", moments, "P_even(F=0) lower", even0,
      "delta lower", binary_bound, "gap", binary_bound-target)
print("q>=4 delta lower", large_field_bound, "gap", large_field_bound-target)
assert all(p >= (binary_bound if q == 2 else large_field_bound)
           for (m,q),p in results.items())
```
