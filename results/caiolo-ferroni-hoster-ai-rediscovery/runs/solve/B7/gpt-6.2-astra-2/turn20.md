```python
# Test free products, which couple the two ranks differently from truncating
# a direct sum. For A square B the rank of X union Y is
# min(r_A(X)+|Y|, r(A)+r_B(Y)). A proper flat with X != E(A) has
# nullity_B(Y)<r(A)-r_A(X); its restriction is (A|X) plus |Y| coloops.
# The other flats are E(A) union Y for Y a flat of B.
import math,random,time
from functools import lru_cache as memo
from collections import Counter
import numpy as np
from fractions import Fraction
C=math.comb
def b(r):return ('b',r,r)
def u(r,n):return b(r) if r==n else ('u',r,n)
def pg(r,q):return b(r) if r<=1 else ('p',r,(q**r-1)//(q-1),q)
def pair(a,c,w):
    if not a[1]:return c
    if not c[1]:return a
    if w=='d':
        if a[0]==c[0]=='b':return b(a[1]+c[1])
        a,c=sorted((a,c))
    if w=='f' and c[0]=='b':return pair(a,c,'d')
    return (w,a[1]+c[1],a[2]+c[2],a,c)
def cut(a,r):
    if r>=a[1]:return a
    if a[0] in ('b','u'):return u(r,a[2])
    if a[0]=='t':a=a[3]
    return ('t',r,a[2],a)
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def ranks(a,s):
    R,N=a[1:3]
    if s>N:return ()
    if s==0:return ((0,1),)
    w=a[0]
    if w in ('b','u'):return ((min(s,R),C(N,s)),)
    if w=='p':
        q=a[3];cnt=[]
        for k in range(min(s,R)+1):
            v=(q**k-1)//(q-1)
            y=(C(v,s) if v>=s else 0)-sum(Q(k,j,q)*z for j,z in enumerate(cnt))
            cnt.append(y)
        return tuple((j,y*Q(R,j,q)) for j,y in enumerate(cnt) if y)
    c=Counter()
    if w=='t':
        for k,x in ranks(a[3],s):c[min(k,R)]+=x
    else:
        A,B=a[3:]
        for t in range(max(0,s-B[2]),min(s,A[2])+1):
            for i,x in ranks(A,t):
                for j,y in ranks(B,s-t):
                    v=i+j if w=='d' else min(i+s-t,A[1]+j)
                    c[v]+=x*y
    return tuple(c.items())
@memo(None)
def lower(a,k):
    w,R,N=a[:3]
    if not k:return ((b(0),1),)
    if k==R:return ((a,1),)
    if w in ('b','u'):return ((b(k),C(N,k)),)
    if w=='p':return ((pg(k,a[3]),Q(R,k,a[3])),)
    if w=='t':return lower(a[3],k)
    A,B=a[3:];c=Counter()
    if w=='d':
        for i in range(max(0,k-B[1]),min(k,A[1])+1):
            for v,h in lower(A,i):
                for z,l in lower(B,k-i):c[pair(v,z,'d')]+=h*l
    else:
        for i in range(min(k+1,A[1])):
            s=k-i
            z=sum(y for j,y in ranks(B,s) if j>k-A[1])
            if z:
                for v,h in lower(A,i):c[pair(v,b(s),'d')]+=h*z
        if k>=A[1]:
            for z,h in lower(B,k-A[1]):c[pair(A,z,'f')]+=h
    return tuple(c.items())
@memo(None)
def fib(d):
    return [(-1)**i*C(d-i,i) for i in range(d//2+1)]
@memo(None)
def poly(a,aug):
    r=a[1]
    if r<=1:return (1,)
    h=[0]*((r if aug else r-1)//2+1)
    for k in range(r):
        total=[0]*(k//2+1)
        for t,n in lower(a,k):
            for j,x in enumerate(poly(t,True)):total[j]+=n*x
        for l,y in enumerate(fib(r-k-(not aug))):
            y*=(-1)**(r-k+1)
            for i,x in enumerate(total):h[i+l]+=x*y
    return tuple(h)
def cert(h):
    if len(h)<3:return True
    if len(h)==3:return h[1]*h[1]>=4*h[0]*h[2]
    s=Fraction(h[0]*(len(h)-1),h[1]);ln=math.log(s.numerator)-math.log(s.denominator)
    lg=[math.log(c)+i*ln for i,c in enumerate(h)]
    z=sorted(np.roots([math.exp(y-max(lg)) for y in reversed(lg)]),key=lambda a:a.real)
    ts=[s*Fraction(float((a.real+c.real)/2)) for a,c in zip(z,z[1:])]
    if any(t>=0 for t in ts) or any(t>=v for t,v in zip(ts,ts[1:])):return False
    for i,t in enumerate(ts):
        a,b=t.as_integer_ratio();v=h[-1];scale=1
        for x in reversed(h[:-1]):scale*=b;v=v*a+x*scale
        if v*(-1)**(len(h)-2-i)<=0:return False
    return True
def atom():
    r=random.randint(1,8)
    return random.choice([b(r),pg(r,random.choice([2,5,101,65537])),u(r,r+random.choice([1,3,200,10**6]))])
random.seed(572021)
assert poly(u(3,4),False)==(3,5) and poly(b(6),False)==(1,52,136)
start=time.monotonic();done=0
for it in range(5000):
    a=atom()
    for j in range(random.randint(2,6)):
        z=atom()
        if random.getrandbits(1):a,z=z,a
        a=pair(a,z,random.choice('ffd'))
        if a[1]>15 or random.randrange(3)==0:a=cut(a,random.randint(max(2,min(6,a[1])),min(a[1],15)))
    if a[1]<5:continue
    h=poly(a,False)
    if not cert(h):
        import sympy as sp
        P=sp.Poly.from_list(h[::-1],sp.Symbol('t'))
        if sum(m for _,m in P.intervals())<P.degree():
            print("FOUND: free product construction and gamma",a,h,flush=True);break
    done+=1
    if done%60==0:lower.cache_clear();poly.cache_clear();ranks.cache_clear()
    if time.monotonic()-start>235:break
print("exactly certified",done)
```
