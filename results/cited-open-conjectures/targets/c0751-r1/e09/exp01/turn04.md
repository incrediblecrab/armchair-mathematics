```python
from collections import Counter
from functools import lru_cache

def mul(a,b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length()-1)
        b ^= j
    return v

def gcd2(a,b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b = b,a
    return a

@lru_cache(None)
def rev(a,d):
    assert a.bit_length() <= d+1
    return int(format(a,"0%db"%(d+1))[::-1],2)

# In the nonproportional degree-one case the four apex columns
# and K_{-11}=K_{-5}=0 give a*t1=b*t0.  Verify the elimination.
import sympy as sp
a,b,c,e,T0,T1,S0,S1,D = sp.symbols("a b c e T0 T1 S0 S1 D")
edge1 = a*S1 + D*c*T0
recip = b*S0 + D*e*T1
edge2 = a*S0 + D*c*T1 + b*S1 + D*e*T0
res = a*b*edge2 + a*a*recip + b*b*edge1 + D*(a*e+b*c)*(a*T1+b*T0)
print("four-apex elimination remainder:",
      sp.Poly(res,a,b,c,e,T0,T1,S0,S1,D,modulus=2).as_expr())

# Normalize U=a+bY, V=rev_D(b)+rev_D(a)Y.  Write a=j*p,b=j*q
# with gcd(p,q)=1. Proportionality forces t0=h*p,t1=h*q.
# The first edge gives j*rev(h)=rev(j)*h. Coprimality of U,V
# gives gcd(j,rev(j))=1, so h=j*W with W reciprocal. Thus
# A=W U^3, B=W U V^2. Enumerate these as a superset: the
# shadow requirements on the middle have not yet been applied.
@lru_cache(None)
def palindromes(deg):
    vals = []
    for bits in range(1 << (deg//2)):
        half = 1 | (bits << 1)
        v = half | rev(half,deg)
        vals.append(v)
    return vals

def census(k):
    n = 2*k+1
    full = (1 << (n+1))-1
    cnt = Counter()
    dist = Counter()
    for d in range(1,n//3+1):
        for a in range(1,2 << d):
            for b in range(1,2 << d):
                if (a|b).bit_length() != d+1 or not (a|b)&1:
                    continue
                c,e = rev(b,d),rev(a,d)
                if mul(a,e) == mul(b,c):
                    continue
                j = gcd2(a,b)
                if gcd2(j,rev(j,j.bit_length()-1)) != 1:
                    continue
                aa,bb,cc,ee = [mul(x,x) for x in (a,b,c,e)]
                acols = [mul(aa,a),mul(aa,b),mul(bb,a),mul(bb,b)]
                bcols = [mul(cc,a),mul(cc,b),mul(ee,a),mul(ee,b)]
                for w in palindromes(n-3*d):
                    cnt["forms"] += 1
                    A = [mul(w,v) for v in acols]
                    if A[0]|A[1]|A[2]|A[3] != full:
                        continue
                    B = [mul(w,v) for v in bcols]
                    if B[0]|B[1]|B[2]|B[3] != full:
                        continue
                    cnt["full outer shadows"] += 1
                    dist[A[2].bit_count()] += 1
                    if A[2].bit_count() == 1:
                        cnt["singleton at x=-1 in L"] += 1
    print(k,dict(cnt),"min |L_{-1}|:",min(dist,default=None),
          "count at min:",dist[min(dist)] if dist else 0)

for k in (1,5,9,10,11):
    census(k)

a,b,t0,t1 = 7,27,2047,12294
print("recorded k=10: a*t1+b*t0 =",hex(mul(a,t1)^mul(b,t0)))
```
