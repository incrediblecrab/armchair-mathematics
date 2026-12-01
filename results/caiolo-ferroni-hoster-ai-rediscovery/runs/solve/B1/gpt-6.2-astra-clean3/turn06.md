```python
from functools import cache
from math import comb
from itertools import combinations
q=17
@cache
def G(n,k):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1)+q**k*G(n-1,k)
@cache
def F(d,b,S):
    if not S:return 1
    s=S[-1]
    return sum(G(d,i)*comb(b,s-i)*F(i,s-i,S[:-1]) for i in range(max(0,s-b),min(d,s)+1))
def sub(S):
    return [t for j in range(len(S)+1) for t in combinations(S,j)]
def alpha(S):
    return F(8,q**4,S)+(q**16*(F(4,1,S[:-1])-F(4,1,S)) if 4 in S else 0)
def beta(S):
    return sum((-1)**(len(S)-len(T))*alpha(T) for T in sub(S))
for S in [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]:
    print('beta',S,beta(S))
g0=beta((1,2,3,4))
g1=sum(beta(S) for S in [(2,3,4),(1,3,4),(1,2,4)])
g2=beta((2,4))
h1=4*g0+g1;h2=6*g0+2*g1+g2
print('gamma:',g0,g1,g2)
print('polynomial coefficients:',g0,h1,h2,h1,g0)
print('discriminant:',g1*g1-4*g0*g2)
print('number of elements:',G(8,1)+q**4)
```

