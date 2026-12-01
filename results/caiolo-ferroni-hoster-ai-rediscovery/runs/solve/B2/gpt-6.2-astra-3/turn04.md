```python
from math import comb
from functools import lru_cache
from itertools import combinations
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def pf(q,d,n,S):
    if not S:return 1
    s=S[-1]
    return sum(ga(d,a,q)*comb(n,s-a)*pf(q,a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
def calc(q):
    m=q**4;b=q**16
    hypers=[(ga(8,4,q)-b,4,0),(b,4,1),(m*ga(8,3,q)-b*ga(4,3,q),3,1)]+[(ga(8,4-t,q)*comb(m,t),4-t,t) for t in (2,3,4)]
    def f(S):
        if not S or S[-1]!=4:return pf(q,8,m,S)
        return sum(n*pf(q,d,t,S[:-1]) for n,d,t in hypers)
    def beta(S):
        return sum((-1)**(len(S)-k)*f(T) for k in range(len(S)+1) for T in combinations(S,k))
    A={1,2,3,4}
    a=beta((1,2,3,4))
    b1=sum(beta(tuple(sorted(A-{j}))) for j in (1,2,3))
    c=beta((2,4))
    return (a,b1,c)
for q in (2,3,5,7,11,13,17,19,23,31,43,59,83,97,128,256,1024,16384):
    a,b,c=calc(q)
    print(q, b*b/(4*a*c), [round(b/a,6),round(c/a,6)])
    if b*b<4*a*c:
        print("witness",q,"gamma",a,b,c,"dual",a,4*a+b,6*a+2*b+c,4*a+b,a,"disc",b*b-4*a*c)
        break
```
