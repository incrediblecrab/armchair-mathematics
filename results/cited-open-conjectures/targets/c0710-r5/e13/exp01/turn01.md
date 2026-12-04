```python
from math import comb, prod
from itertools import combinations
from sympy import factorint

def b(m):
    r = 3*m - (1 if m % 2 == 0 else 2)
    return (r*r-1)//24

def bounds(m, L):
    W = b(m)-1
    B = 1+W//(L+1)
    k,r = divmod(m,B)
    return B*comb(k,2)+k*r, m-B

def least_L(m):
    lo,hi = -1,512
    assert max(bounds(m,hi)) >= 257, (m,bounds(m,hi))
    while hi-lo>1:
        mid=(lo+hi)//2
        if max(bounds(m,mid)) >= 257: hi=mid
        else: lo=mid
    return hi

Ls={m:least_L(m) for m in range(24,1025)}
print("At 512: minimum guaranteed pairs, m =", min((max(bounds(m,512)),m) for m in Ls))
for lo,hi in [(24,32),(33,64),(65,128),(129,256),(257,512),(513,1024)]:
    print("m range, min/max sufficient L:",lo,hi,min(Ls[m] for m in range(lo,hi+1)),max(Ls[m] for m in range(lo,hi+1)))
print("b23, b64, b128, b256, b1024:",*[b(m) for m in (23,64,128,256,1024)])

# For full prime powers t1<...<t9 of T and S=t1*...*tj,
# c*T/S is a root period with at most 2^(9-j) allowed residues
# after retaining only the other signs (also retain odd parity if c=2).
# The root span is < c*sqrt(T*b(m)); thus T/S^2 >= b(m)
# implies m <= 2^(9-j). For j=1,2 use S <= T^(j/9).
Tmin=prod([2,3,5,7,11,13,17,19,23])
for j,m in [(1,1024),(2,256)]:
    print("projection",j,"integer power bound:",Tmin**(9-2*j)>b(m)**9)

# j=3: if t3 >= 19, T/S^2 > t3^3 >= 19^3.
# Otherwise explicitly minimize the ratio. Given the first three
# bases, choose the six smallest admissible powers of distinct new primes.
from fractions import Fraction
powers=[(v,next(iter(factorint(v)))) for v in range(2,200) if len(factorint(v))==1]
best=None
for first in combinations([(v,p) for v,p in powers if v<19],3):
    s={p for v,p in first}
    if len(s)!=3: continue
    tail=[]
    for v,p in powers:
        if v>first[-1][0] and p not in s:
            tail.append(v); s.add(p)
            if len(tail)==6: break
    assert len(tail)==6
    vals=[v for v,p in first]+tail
    item=Fraction(prod(tail),prod(vals[:3])),vals
    if best is None or item<best: best=item
print("three-deletion bounds:",19**3,best,"versus",b(128))
print("L for remaining m:",[(m,Ls[m]) for m in range(24,65)])
```
