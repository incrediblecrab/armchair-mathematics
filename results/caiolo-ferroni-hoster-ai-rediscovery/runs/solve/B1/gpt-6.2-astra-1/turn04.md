```python
from math import comb
from functools import lru_cache

def data(q):
    @lru_cache(None)
    def gb(d,i):
        if not 0<=i<=d:return 0
        if not i or d==i:return 1
        return gb(d-1,i-1)+q**i*gb(d-1,i)
    m=q**4
    bs=q**16
    def flats(d,n,k):
        for i in range(min(k,d)+1):
            j=k-i
            if j<=n: yield (i,j),gb(d,i)*comb(n,j)
    def hp():
        yield (4,0),gb(8,4)-bs
        yield (4,1),bs
        yield (3,1),m*gb(8,3)-bs*gb(4,3)
        for j in (2,3,4):
            yield (4-j,j),gb(8,4-j)*comb(m,j)
    @lru_cache(None)
    def prodflag(d,n,S):
        if not S:return 1
        k=S.bit_length()
        return sum(c*prodflag(a,b,S^(1<<(k-1))) for (a,b),c in flats(d,n,k))
    f=[prodflag(8,m,s) if s<8 else sum(c*prodflag(d,n,s^8) for (d,n),c in hp()) for s in range(16)]
    b=f[:]
    for k in (1,2,4,8):
        for s in range(16):
            if k&s:b[s]-=b[k^s]
    a,b1,c=b[15],b[14]+b[13]+b[11],b[10]
    return a,b1,c
for q in (2,3,4,5,7,8,9,11,13,16,19,23,29,31,37,43,47,53,64,97,128,256,512,1024,65536):
    a,b,c=data(q); print(q,b*b/(4*a*c),flush=True)
    if b*b<4*a*c:
        print("gamma",a,b,c,"H",a,4*a+b,6*a+2*b+c,"disc",b*b-4*a*c)
        break
```
