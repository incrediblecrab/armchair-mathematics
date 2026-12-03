```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

import math, time
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
import numpy as np
from scipy.linalg import eigvalsh

start = time.monotonic()
getcontext().prec = 150
runs = [(40,7),(48,8),(56,9),(64,10),(74,11),(82,12),(92,13),
        (100,14),(110,15),(120,16),(128,17),(138,18),(148,19),
        (158,20),(168,21),(178,22),(188,23),(198,24)]

def comparator(n,j):
    h = n//2-j
    den = (j-1)**(h-1)
    bits = den.bit_length()+26
    q = 1<<bits
    mid = math.isqrt((j*q)**2//(j-1))
    w = 2*((q+den-1)//den)+3
    roots = []
    for s in (1,-1):
        def pd(m):
            old,cur = 1,m-s*q
            for _ in range(h-1):
                if cur <= 0: return False
                old,cur = cur,m*cur-q*q*old
            return m*cur-j*q*q*old > 0
        l,r = mid-w,mid+w
        assert not pd(l) and pd(r)
        while r-l>1:
            m=(l+r)//2
            if pd(m): r=m
            else: l=m
        roots.append(l)
    u,v=roots
    return bits,u-v-1,u-v+1

def code(t,k,d,via):
    leaves=lambda k:((),)*k
    if d:
        h=leaves(k)
        for _ in range(d-1): h=(h,)
        stem=(h,)
    else: stem=leaves(k)
    node=lambda children:tuple(sorted(children))
    cA=node(stem+((leaves(t-1),),)*(t-1))
    cB=node(stem+leaves(t-1))
    a=node(((cA,),)+leaves(t-1-via))
    return ((a,) if via else a), (node((cB,)+leaves(t-1)),)

def limb_proposal(t,k,d,bits):
    M=np.zeros((d+5,d+5))
    def edge(i,j,w):
        M[i,j]=M[j,i]=w
    for i in range(d): edge(i,i+1,1)
    edge(0,d+1,math.sqrt(k))
    edge(d,d+2,math.sqrt(t-1))
    edge(d,d+3,1)
    edge(d+3,d+4,math.sqrt(t))
    x=D.from_float(float(eigvalsh(M,subset_by_index=(d+4,d+4),
                                   check_finite=False)[0]))
    q=1<<bits
    if bits>48:
        for _ in range(10):
            xx=x*x
            e=x*(xx-t); de=3*xx-t
            p=xx*(xx-2*t)+t*(t-1); dp=4*e
            for _ in range(d):
                p,e,dp,de=x*p-e,p,p+x*dp-de,dp
            step=(x*p-k*e)/(p+x*dp-k*de)
            x-=step
            if abs(step)*q < D("0.001"): break
    return int(x*q)

class MorePrecision(Exception): pass

def count(t,k,d,via,m,bits):
    # Tree Sturm count above (2m+1)/2^(bits+1). Every interval encloses
    # a real LDL pivot by outward-rounded INTEGER division. The odd
    # dyadic cannot be a root of a monic integer principal minor.
    z=2*m+1
    assert z>0
    q2=1<<(2*bits+2)
    zz=z*z
    g=z*(zz-t*q2)
    guard=40
    while True:
        Z=z<<guard
        R2=q2<<(2*guard)
        def sign(L,H):
            if L>0: return 0
            if H<0: return 1
            raise MorePrecision
        def leafpot(h):
            v=(h*q2)<<guard
            return Z+(-v)//z,Z-v//z
        try:
            neg=(t-1)*int(g<0)
            L,H=leafpot(k)
            if d:
                for _ in range(d):
                    neg+=2*sign(L,H)
                    L,H=Z+(-R2)//L,Z-R2//H
            V=((t-1)*q2*(zz-(t-1)*q2))<<guard
            AL,AH=L+(-V)//g,H-V//g
            V=((t-1)*q2)<<guard
            BL,BH=L+(-V)//z,H-V//z
            neg+=sign(AL,AH)
            pots=[(Z,Z),leafpot(t-1-via)]
            if via: pots.append((Z,Z))
            pots.extend(((Z,Z),leafpot(t-1),(BL,BH)))
            for L,H in pots:
                AL,AH=L+(-R2)//AL,H-R2//AH
                neg+=sign(AL,AH)
            return neg
        except MorePrecision:
            guard*=2

for via,u,v in [(0,202744690505182838625515,202744283433482457942033),
                (1,202744513336988290168917,202744352632817867131883)]:
    assert [count(2,6,6,via,m,76) for m in (u+1,u-1,v+1,v-1)]==[0,1,1,2]
print("order-36 Sturm cross-check passed",flush=True)

def certify(n,t,k,d,via,p,cl,ch,bits,center):
    Q=1<<bits
    w=max(2,(100*ch*Q+(1<<p)-1)>>p)
    a,b=center-w,center+w
    ct=lambda m:count(t,k,d,via,m,bits)
    if a>1 and ct(a)==ct(b)==1:
        l,h=0,a
        m=max(1,min(h-1,center-Q//32))
        while True:
            c=ct(m)
            if c==2: break
            if c>2: l=m
            else: h=m
            if h-l<=1: break
            m=(l+h)//2
        if c==2:
            # Counts at probes m,a,b,16Q are 2,1,1,0 respectively;
            # the last follows from rho^2 <= n-1. Thus both highest
            # roots are isolated separately, and g(T)>(b-a)/Q.
            assert ((b-a)<<p)>=200*ch*Q
            return None
    bits=p+4
    Q=1<<bits
    vals=[]
    for rank in (1,2):
        l,h=0,16*Q
        while h-l>1:
            m=(l+h)//2
            if count(t,k,d,via,m,bits)>=rank: l=m
            else: h=m
        vals.append(l)
    u,v=vals
    assert u>v+1
    assert [count(t,k,d,via,m,bits) for m in (u+1,u,v+1,v)]==[0,1,1,2]
    return F((u-v-1)<<p,Q*ch),F((u-v+1)<<p,Q*cl),(bits,u,v)

stats=Counter()
near=[]
def summary(n):
    print("through",n,"counts",dict(stats),"seconds",round(time.monotonic()-start,1),
          flush=True)
    if near:
        a,b,rec,iv,comp=min(near,key=lambda r:r[1])
        print("closest refined: (n,t,k,d,via,j), (bits,u,v), comparator gap,"
              " ratio * 10^6 bounds",rec,iv,comp,
              math.floor(10**6*a),math.ceil(10**6*b),flush=True)

for n in range(38,200,2):
    j=next(j for end,j in runs if n<=end)
    p,cl,ch=comparator(n,j)
    seen=set()
    for t in range(2,13):
        s=(n-t*(t+3))//2-1
        for k in range(s+1):
            d=s-k
            assert max(d,6)<n-19
            bits=min(p+4,max(48,math.ceil(d*math.log2(max(2,k-1)))+36))
            center=None
            for via in (0,1):
                key=code(t,k,d,via)
                if key in seen:
                    stats["duplicate"]+=1
                    continue
                seen.add(key)
                if center is None: center=limb_proposal(t,k,d,bits)
                rec=(n,t,k,d,via,j)
                res=certify(n,t,k,d,via,p,cl,ch,bits,center)
                if res is None:
                    stats["ratio >200"]+=1
                else:
                    a,b,iv=res
                    stats["refined loss" if a>1 else "potential win"]+=1
                    near.append((a,b,rec,iv,(p,cl,ch)))
                    if a<=1: print("CANDIDATE",rec,iv,(p,cl,ch),flush=True)
    if n%10==0 or n==198: summary(n)
    if time.monotonic()-start>255:
        summary(n)
        break
```
