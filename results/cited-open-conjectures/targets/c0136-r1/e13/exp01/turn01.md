```python
from functools import cache
from itertools import combinations
from math import comb, factorial
from collections import Counter
import shutil

G = 51
primes = [p for p in range(2, 2*G+2) if all(p % q for q in range(2, int(p**0.5)+1))]
def mink(g):
    t = 1
    for p in primes:
        k = 2*g//(p-1)
        while k:
            t *= p**k
            k //= p
    return t
T = [mink(g) for g in range(G+1)]
handle = [0] + [T[g]//(12*T[g-1]) for g in range(1,G+1)]
split = [[T[g]//(T[h]*T[g-h]) for h in range(g+1)] for g in range(G+1)]

@cache
def F(z,m,A):
    r = len(A)
    w = m + sum(A)-r
    g, rem = divmod(w-z+3,3)
    n = z+m+r
    if rem or g < 0 or 2*g-2+n <= 0:
        return 0
    if g == 0:
        return factorial(n-3)//(2**m * prod_factorials(A))
    if z:
        if (z,m,A) == (1,1,()):
            return T[1]//24
        v = m*(2*g+n-4)*F(z-1,m-1,A) if m else 0
        for j,a in enumerate(A):
            B = A[:j]+A[j+1:]
            v += F(z-1,m+1,B) if a == 3 else F(z-1,m,tuple(sorted(B+(a-1,))))
        return v
    if n == 1:
        return T[g]//(24**g*factorial(g))
    if r:
        m0, B, d = m, A[:-1], A[-1]
    else:
        m0, B, d = m-1, (), 2
    P = B+(d+1,)
    rhs = handle[g]*F(4,m0,P)
    for k in range(len(B)+1):
        for J in combinations(range(len(B)),k):
            L = tuple(B[j] for j in J)+(d+1,)
            R = tuple(b for j,b in enumerate(B) if j not in J)
            wl = sum(L)-len(L)
            for i in range((-1-wl)%3,m0+1,3):
                h = (wl+i+1)//3
                if 0 < h < g:
                    rhs += comb(m0,i)*split[g][h]*F(2,i,L)*F(2,m0-i,R)
    ans, rem = divmod(rhs,2*g+n-1)
    assert rem == 0, (z,m,A,rem)
    if m0:
        ans -= m0*(2*g+n-3)*F(0,m0-1,P)
    for j,b in enumerate(B):
        C = B[:j]+B[j+1:]+(d+1,)
        ans -= F(0,m0+1,C) if b == 3 else F(0,m0,tuple(sorted(C+(b-1,))))
    return ans

def prod_factorials(A):
    v = 1
    for a in A:
        v *= factorial(a)
    return v

def vp(x):
    assert x
    v = 0
    while x%5 == 0:
        x //= 5
        v += 1
    return v

t = vp(T[G])
u = T[G]//5**t
for r,profiles in [(0,[(150,())]),(1,[(151-d,(d,)) for d in range(3,152)])]:
    hist = Counter()
    for m,A in profiles:
        X = F(0,m,A)
        hist[max(0,t-vp(X))] += 1
        if A == (125,):
            print("anchor: 5^25 I mod 125 =", X//5**(t-25)*pow(u,-1,125)%125,
                  "divisibility remainder", X%5**(t-25))
    print("r, count, denominator exponent histogram:",r,len(profiles),sorted(hist.items()))
print("t, cache, compiler:",t,F.cache_info(),shutil.which("g++") or shutil.which("clang++"))
```
