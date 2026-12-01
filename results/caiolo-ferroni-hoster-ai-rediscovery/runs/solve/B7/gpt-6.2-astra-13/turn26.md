```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from itertools import combinations
from collections import Counter
import time

# A relaxation of all possible flags: after contraction of a parallel
# class, the other parallel classes may merge, but none can split.
@cache
def merge(p):
    z=set()
    for i in range(len(p)):
        for j in range(i):
            z.add(tuple(sorted(p[:j]+p[j+1:i]+p[i+1:]+(p[i]+p[j],))))
    return z
@cache
def children(p,k):
    if k==1:return ((sum(p),),)
    out={p};todo=[p]
    while todo:
        P=todo.pop()
        if len(P)>k:
            for t in merge(P):
                if t not in out:out.add(t);todo.append(t)
    return tuple(out)
@cache
def Z(k,v):
    return sum(comb(k-i,i)*(-v)**i for i in range(1+k//2))
def flag(s,v):
    r=len(s)-1;G=[0];D=[1]*(r+1)
    for j in range(1,r+1):
        for i in range(j):D[i]*=comb(s[j]-s[i]-1,s[j]-s[j-1]-1)*factorial(s[j]-s[j-1])
        G.append(D[0]*Z(j-1,v)+v*sum(comb(s[j],s[i])*G[i]*D[i]*Z(j-i-2,v) for i in range(1,j-1)))
    return G[-1]
def check(n,r,V):
    # All arithmetic integral: scale flag polynomials by den^floor((r-1)/2).
    table={}
    for seq in combinations(range(2,n),r-2):
        s=(0,1,*seq,n)
        table[s]=tuple(int((-1)**j*flag(s,-v)*v.denominator**((r-1)//2)) for j,v in enumerate(V,1))
    @cache
    def opt(s,p):
        k=r-len(s)+1
        if k==1:return table[s+(n,)]
        out=[0]*len(V)
        for a,m in Counter(p).items():
            l=list(p);l.remove(a)
            lo=tuple(map(min,zip(*(opt(s+(s[-1]+a,),q) for q in children(tuple(l),k-1)))))
            for j,b in enumerate(lo):out[j]+=m*b
        return out
    out=opt((0,),(1,)*n);print(n,r,[str(t) for t in V],[('+' if v>0 else '-') for v in out],opt.cache_info(),flush=True)
    opt.cache_clear()
for n,r,vals in [(16,8,['1/40','1/4']),(16,8,['1/42','1/4']),(17,6,['1/11']),(17,8,['1/42','1/4']),(17,9,['1/57','1/7','5/6']),(17,10,['1/165','1/12','2/5'])]:
    check(n,r,list(map(Fraction,vals)))
```
