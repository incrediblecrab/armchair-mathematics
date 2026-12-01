```python
from math import comb, prod
from functools import lru_cache

q=17
@lru_cache(None)
def gauss(n,k):
    return prod(q**n-q**i for i in range(k))//prod(q**k-q**i for i in range(k)) if k<=n else 0
@lru_cache(None)
def flags(d,n,S):
    if not S:return 1
    k=S[-1]
    return sum(gauss(d,i)*comb(n,k-i)*flags(i,k-i,S[:-1])
               for i in range(max(0,k-n),min(d,k)+1))
def subsets(S):
    from itertools import combinations
    for j in range(len(S)+1):yield from combinations(S,j)
def alpha(S):
    ans=flags(8,q**4,S)
    if 4 in S:ans+=q**16*(flags(4,1,S[:-1])-flags(4,1,S))
    return ans
def beta(S):return sum((-1)**(len(S)-len(T))*alpha(T) for T in subsets(S))
print("beta:")
for S in [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]:print(S,beta(S))
a,b,c=beta((1,2,3,4)),sum(beta(S) for S in [(2,3,4),(1,3,4),(1,2,4)]),beta((2,4))
print("gamma",a,b,c)
print("H",a,4*a+b,6*a+2*b+c,4*a+b,a)
print("discriminant",b*b-4*a*c)
print("points",gauss(8,1)+q**4,"q^4",q**4,"3^8 mod17",pow(3,8,17))
```
