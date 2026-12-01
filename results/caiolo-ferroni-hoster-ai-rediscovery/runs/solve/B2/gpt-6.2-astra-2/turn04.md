```python
from math import comb
from itertools import combinations
from functools import cache

q = 17
@cache
def gaussian(a,i):
    if i == 0 or i == a: return 1
    return gaussian(a-1,i-1) + q**i * gaussian(a-1,i)

@cache
def flags(a,b,S):
    if not S: return 1
    s = S[-1]
    return sum(gaussian(a,i)*comb(b,s-i)*flags(i,s-i,S[:-1])
               for i in range(max(0,s-b),min(a,s)+1))

def beta(alpha,S):
    return sum((-1)**(len(S)-k)*alpha(T)
               for k in range(len(S)+1) for T in combinations(S,k))

def actual(S):
    y = flags(8,q**4,S)
    if 4 in S:
        y += q**16 * (flags(4,1,S[:-1]) - flags(4,1,S))
    return y

sets = [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]
v=[beta(actual,S) for S in sets]
A,B,C = v[0],sum(v[1:4]),v[4]
h=[A,4*A+B,6*A+2*B+C,4*A+B,A]
print("flag h entries:",v)
print("gamma:", A,B,C)
print("coefficients:",h)
print("discriminant:",B**2-4*A*C)
print("ground set size:",(q**8-1)//(q-1)+q**4)
```

