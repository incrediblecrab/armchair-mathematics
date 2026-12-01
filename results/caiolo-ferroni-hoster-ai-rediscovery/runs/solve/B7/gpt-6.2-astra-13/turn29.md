```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from itertools import combinations
from collections import Counter
import time
ts=time.monotonic()
seps={
5:'1/2',6:'1/8',7:'1/18 2/3',8:'1/36 1/4',9:'1/55 1/7 5/6',
10:'1/150 1/12 5/12',11:'1/200 1/18 1/4 5/4',
12:'1/450 1/29 1/7 3/5',13:'1/500 1/32 1/8 2/5 3/2',
14:'1/1225 1/77 1/13 1/4 4/5',
15:'1/1308 1/85 1/17 1/5 1/2 2',
16:'1/1684 1/92 1/20 1/7 1/3 1',
17:'1/1723 1/108 1/25 1/8 1/3 1 2',
18:'1/1938 1/124 1/28 1/10 1/3 1/2 1',
19:'1/1965 1/132 1/32 1/12 1/4 1/2 1 2'}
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
def check(n,r):
    vs=list(map(Fraction,seps[r].split()))
    d=(r-1)//2
    assert len(vs)==d-1
    W=[tuple((-1)**j*(-v.numerator)**i*v.denominator**(d-i) for i in range(d+1)) for j,v in enumerate(vs,1)]
    vals={}
    for seq in combinations(range(2,n),r-2):
        s=(0,1,*seq,n);p=flag(s)
        assert p[0]>0 and p[-1]>0
        vals[s]=tuple(sum(a*b for a,b in zip(w,p)) for w in W)
    fail=[]
    for j,v in enumerate(vs):
        if all(a[j]>0 for a in vals.values()):continue
        @cache
        def opt(s,p):
            k=r-len(s)+1
            if k==1:return vals[s+(n,)][j]
            t=0
            for a,m in Counter(p).items():
                l=list(p);l.remove(a)
                t+=m*min(opt(s+(s[-1]+a,),q) for q in children(tuple(l),k-1))
            return t
        if opt((0,),(1,)*n)<=0:fail.append(str(v))
        opt.cache_clear()
    return fail
for r in [12,13,6,7,8,9,10,11,5,14,15,16,17,18,19]:
    failed={}
    for n in range(19,r-1,-1):
        v=check(n,r)
        if v:failed[n]=v
    print("rank",r,"checked all n through 19; failed separators:",failed,"elapsed",round(time.monotonic()-ts),flush=True)
    if time.monotonic()-ts>240:break
``
