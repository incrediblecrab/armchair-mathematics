```python
from math import comb, prod
from functools import lru_cache
from itertools import combinations
def ga(n,k,q):
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(i+1)-1 for i in range(k))
def calc(q,d,n,r):
    @lru_cache(None)
    def a(e,m,S):
        if not S:return 1
        s=S[-1]
        return sum(ga(e,i,q)*comb(m,s-i)*a(i,s-i,S[:-1]) for i in range(max(0,s-m),min(s,e)+1))
    def beta(S):
        return sum((-1)**(len(S)-k)*sum(a(d,n,T) for T in combinations(S,k)) for k in range(len(S)+1))
    g=[0]*((r-1)//2+1)
    for k in range(len(g)):
        for T in combinations(range(1,r-1),k):
            if all(j-i>1 for i,j in zip(T,T[1:])):
                g[k]+=beta(tuple(i for i in range(1,r) if i not in T))
    return g
for q in [2,3,5,7,11,17,31,61,97,257,1021]:
    A=calc(q,8,q**4,5); B=calc(q,4,1,5)
    a,b,c=g=[v-q**16*w for v,w in zip(A,B)]
    print(q, 'normalized', round(b/a,6), round(c/a,6),'ratio',round(b*b/(a*c),6), 'nonreal', b*b<4*a*c)
    if b*b<4*a*c:
        print('A,B,g,disc:',A,B,g,b*b-4*a*c)
        break
```
