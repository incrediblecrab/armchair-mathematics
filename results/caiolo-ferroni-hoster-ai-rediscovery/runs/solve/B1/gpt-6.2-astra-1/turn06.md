```python
from math import comb, prod
from functools import lru_cache
from itertools import combinations

for q in (17,19):
    @lru_cache(None)
    def gb(n,k):
        return prod(q**n-q**i for i in range(k))//prod(q**k-q**i for i in range(k))
    @lru_cache(None)
    def flags(d,n,S):
        if not S:return 1
        k=S[-1]
        return sum(gb(d,i)*comb(n,k-i)*flags(i,k-i,S[:-1])
                   for i in range(max(0,k-n),min(d,k)+1))
    def alpha(S):
        ans=flags(8,q**4,S)
        if 4 in S:ans+=q**16*(flags(4,1,S[:-1])-flags(4,1,S))
        return ans
    def beta(S):
        return sum((-1)**(len(S)-k)*alpha(T) for k in range(len(S)+1) for T in combinations(S,k))
    vals=[beta(S) for S in [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]]
    a,b,c=vals[0],sum(vals[1:4]),vals[4]
    print(q, "beta",*vals, "gamma",a,b,c,"H",a,4*a+b,6*a+2*b+c,4*a+b,a,"D",b*b-4*a*c,"size",gb(8,1)+q**4,sep="\n")
```

