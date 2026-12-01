```python
from math import comb, log
from functools import lru_cache

@lru_cache(None)
def st(n,k):
    if n==k: return 1
    if k<=0 or k>n: return 0
    return st(n-1,k-1)+(n-1)*st(n-1,k)

def split_tables(s,m):
    tab={(s,0):1}
    out=[]
    for i in range(m):
        d={}
        for (b,z),v in tab.items():
            for j in range(1,b+1):
                key=j,z+b
                d[key]=d.get(key,0)+v*st(b,j)
        tab=d
        out.append([(z,v) for (b,z),v in tab.items() if b==1])
    return out

best=[]
for s in (2,3,5,8,12,16,24,32,48):
    tt=split_tables(s,7)
    for N in sorted({0,1,3,6,10,s//2,s,2*s,4*s,8*s,16*s,32*s,64*s}):
        a=[sum(v*z**N for z,v in t) for t in tt]
        for j in range(1,len(a)-1):
            delta=2*log(a[j])-log(a[j-1])-log(a[j+1])
            best.append((delta/(s+N),s,N,j+1,delta))
print(sorted(best)[:12])
```

