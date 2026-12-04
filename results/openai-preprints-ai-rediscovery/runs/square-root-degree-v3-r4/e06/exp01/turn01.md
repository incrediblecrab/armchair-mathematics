```python
from math import comb
from collections import Counter

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def profiles(m,budget):
    def rec(b,left,cost,p):
        if b==6:
            if cost+6*left<=budget: yield (*p,left)
            return
        for x in range(min(left,1 if b==0 else 11 if b==1 else left)+1):
            if cost+b*x+(b+1)*(left-x)<=budget:
                yield from rec(b+1,left-x,cost+b*x,p+[x])
    yield from rec(0,m,0,[])

ps=list(profiles(32,56))
print("initial profiles",len(ps))
for n in [10,11,12,13,14,15,16,18,20,24,32,56]:
    ok=[p for p in ps if all(sum(a*C(n-6,k-b) for b,a in enumerate(p))<=C(n,k) for k in range(n+1))]
    print(n,len(ok), Counter(sum(i*a for i,a in enumerate(p)) for p in ok), ok[:2])
``` 

