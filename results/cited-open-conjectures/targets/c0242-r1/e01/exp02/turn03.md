```python
from math import comb, factorial, isqrt, prod
from fractions import Fraction

# Base of the induction 10*pi(x) <= x for every x >= 2^21.
# For x >= 2^22, m=floor(x/2), every prime m+1 < p <= x divides
# binom(x,m). Thus pi(x) <= pi(m)+1+x/21 <= x/20+1+x/21 <= x/10.
lo, hi = 1 << 21, 1 << 22
prime = bytearray(b"\x01") * hi
prime[0:2] = b"\x00\x00"
for p in range(2, isqrt(hi-1)+1):
    if prime[p]:
        prime[p*p::p] = b"\x00" * ((hi-1-p*p)//p+1)
count = sum(prime[:lo])
max_excess, argmax = -hi, None
for x in range(lo, hi):
    count += prime[x]
    excess = 10*count-x
    if excess > max_excess:
        max_excess, argmax = excess, x
assert max_excess <= 0
print("pi base [lo,hi):", lo, hi, "max(10*pi(x)-x), first argmax:", max_excess, argmax)
print("pi(hi-1):", count)

# At n=2^44, 3 log(n) < 132 < n^(1/5)/2^(6/5).
# The ratio n^(1/5)/log(n) increases for log(n)>5.
print("large-n cutoff: 132^5 =", 132**5, "< 2^38 =", 2**38)
assert 132**5 < 2**38

# Independent direct adjacent-binomial check on the first algebraic candidate.
a,b,c,n = 19,21,35,13699
t, h, v = (c-a)//2, (n-a)//2, (n+a)//2
B = Fraction(prod(range(h-t+1,h+1)), prod(range(v+1,v+t+1)))
assert B == Fraction(comb(n,h-t),comb(n,h))
ratio = Fraction(c*(c*c-b*b),a*(b*b-a*a))*B
print("first candidate:", (a,b,c,n), "LHS/RHS:", ratio)
print("v2(LHS/RHS):", (ratio.numerator & -ratio.numerator).bit_length()
                       - (ratio.denominator & -ratio.denominator).bit_length())

# Check the smooth-block lemma on the same denominator interval:
# remove one entry of maximal p-adic valuation for each prime p in the block.
# Each other entry's p-part divides its distance from the removed p-maximum.
block = list(range(v+1,v+t+1))
def vp(x,p):
    e=0
    while x%p==0:
        e+=1
        x//=p
    return e
used = {p for p in range(2,block[-1]+1) if prime[p] and any(x%p==0 for x in block)}
removed = {max(range(t),key=lambda j:vp(block[j],p)) for p in used}
rest = prod(x for j,x in enumerate(block) if j not in removed)
assert factorial(t-1) % rest == 0
print("sample prime > c in denominator block:", min(p for p in used if p>c),
      "block:", (block[0],block[-1]))
```
