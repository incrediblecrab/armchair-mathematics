```python
from itertools import product
from math import comb, prod

def verify(q):
    def ga(d,i):
        return prod(q**d-q**j for j in range(i))//prod(q**i-q**j for j in range(i))
    def flags(d,n,S):
        total=0
        for I in product(*(range(min(d,t)+1) for t in S)):
            u=v=k=0
            ways=1
            for t,i in zip(S,I):
                h=t-i
                if i<u or not v<=h<=n:
                    ways=0
                    break
                ways*=ga(d-u,i-u)*comb(n-v,h-v)
                u,v=i,h
            total+=ways
        return total
    alpha=[]
    for mask in range(16):
        S=tuple(j+1 for j in range(4) if (1<<j)&mask)
        count=flags(8,q**4,S)
        if 4 in S:count+=q**16*(flags(4,1,S[:-1])-flags(4,1,S))
        alpha.append(count)
    beta=[sum((-1)**((m^s).bit_count())*alpha[s] for s in range(16) if s&m==s) for m in range(16)]
    a,b,c=beta[15],beta[14]+beta[13]+beta[11],beta[10]
    print('q=',q,'#points=',ga(8,1)+q**4,'beta terms=',[beta[i] for i in [15,14,13,11,10]])
    print('gamma=',a,b,c,'H=',[a,4*a+b,6*a+2*b+c,4*a+b,a],'4ac-b^2=',4*a*c-b*b)
for q in (17,23):verify(q)
```

