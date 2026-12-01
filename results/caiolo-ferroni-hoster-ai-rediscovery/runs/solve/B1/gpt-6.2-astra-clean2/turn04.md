```python
from functools import cache
from math import comb

def compute(q):
    @cache
    def ga(d,a):
        if a<0 or a>d:return 0
        if not a:return 1
        return ga(d-1,a-1)+q**a*ga(d-1,a)
    @cache
    def flags(d,n,S):
        if not S:return 1
        t=S[-1]
        return sum(ga(d,a)*comb(n,t-a)*flags(a,t-a,S[:-1]) for a in range(max(0,t-n),min(d,t)+1))
    A=[]
    for mask in range(16):
        S=tuple(j+1 for j in range(4) if (mask>>j)&1)
        v=flags(8,q**4,S)
        if 4 in S:v+=q**16*(flags(4,1,S[:-1])-flags(4,1,S))
        A.append(v)
    B=A.copy()
    for i in range(4):
        for m in range(16):
            if m>>i&1:B[m]-=B[m^(1<<i)]
    a,b,c=B[15],B[14]+B[13]+B[11],B[10]
    return a,b,c,b*b-4*a*c,A
for q in [2,3,5,7,11,13,16,23,31,43,59,83,101,127,251,509,1009,4096,65537]:
    a,b,c,D,A=compute(q)
    print(q,b/a,c/a,b*b/(4*a*c),D<0)
    if D<0:
        print("gamma=",a,b,c,"\nH=",a,4*a+b,6*a+2*b+c,"\nD=",D,"\nflags=",A)
        break
```
