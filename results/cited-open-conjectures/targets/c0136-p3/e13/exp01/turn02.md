```python
from math import comb, factorial, gcd, lcm, prod
from fractions import Fraction
from collections import Counter
import numpy as np

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

def df(a):
    return prod(range(1, 2*a+2, 2))

# Independent exact three-mark computation using (1-9), setting z=1.
# Homogeneity recovers the omitted exponent of z.
def three(g):
    coef = {}
    for r in range(g+1):
        for s in range(g-r+1):
            t = g-r-s
            coef[r,s] = Fraction(factorial(r), 2**g * 12**t * factorial(t)
                                 * 2**(r+1) * df(r) * 4**s * factorial(r+s+1))
    L = lcm(*(c.denominator for c in coef.values()))
    D = 3*g+1
    def zero():
        return np.zeros((D,D), dtype=object)
    def shift(a,i,j):
        b = zero()
        b[i:,j:] = a[:D-i,:D-j]
        return b
    B = [zero() for _ in range(g+1)]
    for r in range(g+1):
        num = zero()
        for i in range(r+2):
            c = comb(r+1,i)
            num[r+i,2*r+1-i] += c if 3*r+1 < D else 0
            num[r+i,0] += c
            num[0,r+i] += c
        S = zero()
        for i in range(3*r+1):
            for j in range(3*r+1-i):
                S[i,j] = num[i,j] - (S[i-1,j] if i else 0) - (S[i,j-1] if j else 0)
        for s in range(g-r+1):
            c = coef[r,s]
            B[r+s] += S * ((L//c.denominator)*c.numerator)
            if r+s < g:
                S = shift(S,1,0) + shift(S,0,1)
                S = S + shift(S,0,1)
                S = S + shift(S,1,0)
    out = B[0]
    for b in B[1:]:
        out = b + out + shift(out,3,0) + shift(out,0,3)
    return L,out

# The xy contribution of degree 3r+1 for r=g does not enter the
# quotient recurrence up to degree 3r. Use g>=1 so its indices fit.
L,H = three(2)
assert Fraction(H[2,2],L) == Fraction(7,240)
L,H = three(24)
assert Fraction(H[0,0],L) == Fraction(1,24**24 * factorial(24))
hist = Counter()
for a in range(2,25):
    for b in range(a,(72-a)//2+1):
        c = 72-a-b
        assert H[a,b] == H[b,c] and H[a,b] > 0
        hist[max(0,v5(L)-v5(H[a,b]))] += 1
print("length 3 exact denominator exponent histogram:", sorted(hist.items()), "total", sum(hist.values()))

# Workload for a fixed-modulus first sweep versus the high-precision tail.
W=69
val = [v5(df(t+1)) for t in range(W+1)]
target = Counter()
def visit(rem,m,n,z):
    if not rem:
        if n%5==3:
            target[n, z+v5(factorial(24))-12] += 1
        return
    for t in range(m,rem//2+1):
        visit(rem-t,t,n+1,z+val[t])
    if rem>=m and (n+1)%5==3:
        target[n+1,z+val[rem]+4-12] += 1
visit(69,1,0,0)
print("target precision histogram:",sorted(Counter({k:sum(c for (n,j),c in target.items() if j==k) for _,k in target}).items()))
print("targets with k>27:",sum(c for (n,k),c in target.items() if k>27))
for cutoff in [4,5,6,7,8,9]:
    def partition_counts(ts):
        f=[1]+[0]*W
        for t in ts:
            for w in range(t,W+1):
                f[w]+=f[w-t]
        return f
    lo=partition_counts(range(1,cutoff+1))
    hi=partition_counts(range(cutoff+1,W+1))
    print("factorized partition indexing cutoff, low keys, high keys:",cutoff,sum(lo),sum(hi))
```
