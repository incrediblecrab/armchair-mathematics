```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from itertools import combinations
from collections import Counter
import time

# The duplicate-pruning in turn 27 skipped merging equal parts. Use distinct
# pairs of values, requiring multiplicity at least two when values coincide.
@cache
def children(p,k):
    if k==1:return ((sum(p),),)
    out={p};todo=[p]
    while todo:
        P=todo.pop()
        if len(P)==k:continue
        vs=sorted(set(P))
        for i,a in enumerate(vs):
            for b in vs[i:]:
                if a==b and P.count(a)<2:continue
                l=list(P);l.remove(a);l.remove(b);l.append(a+b);z=tuple(sorted(l))
                if z not in out:out.add(z);todo.append(z)
    return tuple(out)
assert (2,2) in children((1,1,1,1),2)
@cache
def Z(k):return tuple((-1)**i*comb(k-i,i) for i in range(1+k//2))
def flag(s):
    r=len(s)-1;G=[[1]];D=[1]*r
    for j in range(1,r+1):
        a=s[j]-s[j-1]
        for i in range(j):D[i]*=comb(s[j]-s[i]-1,a-1)*factorial(a)
        p=[D[0]*z for z in Z(j-1)]
        for i in range(1,j-1):
            m=comb(s[j],s[i])*D[i]
            for k,v in enumerate(Z(j-i-2)):
                for l,f in enumerate(G[i]):p[k+l+1]+=m*v*f
        G.append(p)
    return G[-1]
def check(n,r,vs):
    V=[(j,Fraction(v)) for j,L in enumerate(vs,1) for v in L.split()]
    table={}
    for seq in combinations(range(2,n),r-2):
        s=(0,1,*seq,n);p=flag(s)
        table[s]=tuple((-1)**j*sum(a*(-v.numerator)**i*v.denominator**(len(p)-1-i) for i,a in enumerate(p)) for j,v in V)
    @cache
    def opt(s,p):
        k=r-len(s)+1
        if k==1:return table[s+(n,)]
        out=[0]*len(V)
        for a,m in Counter(p).items():
            l=list(p);l.remove(a)
            lo=map(min,zip(*(opt(s+(s[-1]+a,),q) for q in children(tuple(l),k-1))))
            for j,b in enumerate(lo):out[j]+=m*b
        return out
    out=opt((0,),(1,)*n)
    print(n,r,[[str(v) for (j,v),t in zip(V,out) if i==j and t>0] for i in range(1,len(vs)+1)],flush=True)
    opt.cache_clear()
vs={6:['1/7 1/8 1/9 1/10 1/11 1/12 1/13 2/21 2/23 3/31 3/32 3/34 3/35 4/43 4/41 5/52 5/53 5/54'],
7:['1/15 1/18 1/20 1/22 1/24','1/2 2/3 3/4 4/5 5/6'],
8:['1/33 1/36 1/39 1/42 1/45 1/48 1/51','1/5 2/9 1/4 2/7 1/3'],
9:['1/45 1/50 1/55 1/60 1/65','1/6 1/7 1/8 1/9','2/3 3/4 4/5 5/6 1'],
10:['1/110 1/130 1/150 1/170 1/190 1/210','1/11 1/12 1/13 1/14 1/15','1/3 3/8 2/5 5/12 3/7 1/2'],
11:['1/170 1/200 1/230 1/260','1/16 1/18 1/20 1/22','1/5 2/9 1/4 2/7','1 9/8 5/4 4/3']}
ts=time.monotonic()
for n,rs in [(16,[8]),(17,[6,8,9,10]),(18,[6,8,9,10,11]),(19,[6,7,8,9,10,11])]:
    for r in rs:
        check(n,r,vs[r])
        if time.monotonic()-ts>170:break
    if time.monotonic()-ts>170:break
```
