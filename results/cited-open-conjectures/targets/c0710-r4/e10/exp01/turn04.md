```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,prod
import zlib,base64,time
lib=r'''
from itertools import combinations
from functools import lru_cache
from math import gcd,prod
def can(S):
    g=gcd(*(i-S[0] for i in S))
    t=tuple((i-S[0])//g for i in S)
    return min(t,tuple(t[-1]-i for i in reversed(t)))
def chart(S):
    L=prod(S[1:])
    return tuple(sorted(-L//i for i in S[1:])),L
@lru_cache(None)
def fac(n):
    n=abs(n); p=2; a=[]
    while p*p<=n:
        if not n%p:
            a.append(p)
            while not n%p:n//=p
        p+=1 if p==2 else 2
    return tuple(a+([n] if n>1 else []))
def ins(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:B[k]=v;return True
        v^=B[k]
    return False
def sc(x,p):
    assert x
    if not p:return int(x<0)
    v=0
    while not x%p:x//=p;v^=1
    if p==2:return 4*v+int(x%8 in (3,7))+2*int(x%8 in (3,5))
    return 2*v+int(pow(x%p,(p-1)//2,p)!=1)
def dual(c,p):
    if not p:return c
    if p==2:return (c&1)|((c&2)<<1)|((c&4)>>1)
    v=c>>1
    return v+2*((c&1)^(v*(p%4==3)))
def local(e,p):
    n=len(e); g=n//2
    dim=g if not p else 3*g if p==2 else 2*g
    w=1 if not p else 3 if p==2 else 2
    B={};out=[]
    def add(c):
        if ins(B,sum(x<<(w*i) for i,x in enumerate(c))):out.append(tuple(c))
    for j,b in enumerate(e):
        c=[sc(b-a,p) if a!=b else 0 for a in e]
        for x in c:c[j]^=x
        # The mutable self-coordinate passed in that loop is not a summand.
        c[j]=0
        for i in range(n):
            if i!=j:c[j]^=c[i]
        add(c)
    if not p or len(B)==dim:return out
    def tr(h,d):
        a=[h-d*b for b in e]
        if 0 in a:return
        c=[sc(x,p) for x in a];s=0
        for x in c:s^=x
        if s==0:add(c)
    for x in range(-12,33):
        tr(x,1)
        if len(B)==dim:return out
    dep=0
    for a,b in combinations(e,2):
        t=a-b;k=0
        while not t%p:t//=p;k+=1
        dep=max(dep,k)
    for k in range(-2,dep+(7 if p==2 else 3)):
        for b in e:
            for u in range(1,16 if p==2 else min(2*p,65)):
                if not u%p:continue
                d=p**max(0,-2*k)
                tr(d*b+p**abs(k)*u,d)
                if len(B)==dim:return out
    assert len(B)<=dim
    return out
def desc(e,detail=False):
    n=len(e);P={2}
    for a,b in combinations(e,2):P.update(fac(a-b))
    P=sorted(P);gen=[-1]+P;w=len(gen);B={};log=[]
    for p in [0]+P:
        gs=[sc(a,p) for a in gen];im=local(e,p)
        for c in im:
            row=0
            for i in range(n-1):
                d=dual(c[i]^c[-1],p)
                row|=sum(((d&s).bit_count()%2)<<j for j,s in enumerate(gs))<<(w*i)
            ins(B,row)
        log.append((p,len(im),len(B)))
    r=(n-1)*(w-1)-len(B)
    assert r>=0
    return (r,(n-1)*w,log) if detail else r
def add(P,Q,e,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if not (y+w)%p:return None
        m=sum((x-e[i])*(x-e[(i+1)%3]) for i in range(3))*pow(2*y,-1,p)%p
    else:m=(w-y)*pow(z-x,-1,p)%p
    a=(m*m+sum(e)-x-z)%p
    return a,(m*(x-a)-y)%p
def m24(P,e,p):
    a=add(P,P,e,p);a=add(a,P,e,p)
    for _ in range(3):a=add(a,a,e,p)
    return a
def ordE(e,p):
    return p+1+sum(0 if (h:=prod(x-b for b in e)%p)==0 else 1 if pow(h,(p-1)//2,p)==1 else -1 for x in range(p))
def forb():
    F=[];other=[]
    for T in sorted({can((0,)+s) for s in combinations(range(1,57),3)}):
        e,L=chart(T)
        if any(m24((0,L%p),e,p)!=None for p in (59,61,67,71)):continue
        if desc(e):continue
        k=0
        for p in (59,61,67,71,73,79,83,89,97,101,103,107,109):
            k=gcd(k,ordE(e,p))
            if k==8:break
        (F if k==8 else other).append(T)
    return set(F),other
def jet(S):
    # f-h^2=d2*x^2+d1*x+d0, h the polynomial part of sqrt(f).
    from fractions import Fraction as R
    a=[sum(prod(c) for c in combinations(S,k)) for k in range(7)]
    h1=R(a[1],2);h2=(a[2]-h1*h1)/2;h3=(a[3]-2*h1*h2)/2
    d2=a[4]-h2*h2-2*h1*h3;d1=a[5]-2*h2*h3;d0=a[6]-h3*h3
    if not(d2 or d1):return None
    assert d0.numerator%7 and d0.denominator%7
    A=d2/d0;B=(d1-h1*d2)/d0
    while A.numerator%7==B.numerator%7==0:A/=7;B/=7
    return tuple(v.numerator*pow(v.denominator,-1,7)%7 for v in (A,B))
'''
exec(lib)
print("Reusable standalone arithmetic payload:",base64.b85encode(zlib.compress(lib.encode(),9)).decode(),flush=True)
start=time.monotonic()
F,other=forb()
five={can((0,)+s) for s in combinations(range(1,19),4)}
print("Forbidden quartets:",len(F),"rank-zero others:",len(other),"short five classes covered:",sum(any(can(I) in F for I in combinations(S,4)) for S in five),flush=True)
short={can((0,)+s) for s in combinations(range(1,19),5) if len({0}|{i%7 for i in s})==6}
short=sorted((S for S in short if not any(can(I) in F for I in combinations(S,4))),key=lambda s:(s[-1],s))
stats=Counter();low=[]
for S in short:
    r=desc(chart(S)[0]);stats[r]+=1
    if r<=1:low.append((S,r,jet(S)))
print("Quartet-surviving short sextuples:",len(short),"rank upper bounds:",sorted(stats.items()),"rank-eligible:",low)
print("Elapsed seconds:",round(time.monotonic()-start,1))
```
