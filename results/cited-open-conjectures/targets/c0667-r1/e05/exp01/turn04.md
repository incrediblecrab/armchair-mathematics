```python
import time, math, sys
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
import numpy as np
from scipy.linalg import eigvalsh
from threadpoolctl import threadpool_limits

threadpool_limits(1)
getcontext().prec = 145
start = time.monotonic()
# Turn 2 certified these unique winners against *all* same-order comets.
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
    # The unique edge with both component radii > lambda2 is invariant.
    # Rooted limb codes on that edge, larger limb first, are a complete
    # unrooted isomorphism invariant on this family.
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

def limb_radius(t,k,d,bits):
    # Quotient of B, with one extra isolated zero if k=0. Used only
    # for proposing rational Sturm probes, never to certify a sign.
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
    if bits<43: return int(x*q)
    for it in range(10):
        xx=x*x
        e=x*(xx-t); de=3*xx-t
        p=xx*(xx-2*t)+t*(t-1); dp=4*e
        for _ in range(d):
            p,e,dp,de=x*p-e,p,p+x*dp-de,dp
        step=(x*p-k*e)/(p+x*dp-k*de)
        x-=step
        if abs(step)*q < D("0.001"): return int(x*q)
    raise ArithmeticError(("limb Newton",t,k,d,bits))

def count(t,k,d,via,m,bits):
    # Number of eigenvalues above x=(2m+1)/2^(bits+1), with
    # multiplicities. Every pivot sign is exact. A noninteger dyadic
    # cannot be a root of a monic integer principal-minor polynomial.
    z=2*m+1
    q2=1<<(2*bits+2)
    zz=z*z
    neg=0
    if d:
        old,h=z,zz-k*q2
        neg=2*(h<0)
        for _ in range(d-1):
            old,h=h,z*h-q2*old
            neg+=2*((old<0)!=(h<0))
        sn,sd=q2*old,h
    else:
        sn,sd=k*q2,z
    if sd<0: sn,sd=-sn,-sd
    g=z*(zz-t*q2)
    neg+=(t-1)*(g<0)
    base=z*sd-sn
    A=base*g-(t-1)*sd*q2*(zz-(t-1)*q2)
    Ad=sd*g
    if Ad<0: A,Ad=-A,-Ad
    B=base*z-(t-1)*sd*q2
    Bd=sd*z
    # Path c_A, connector, selected A center, [unused leaf],
    # selected B leaf, B center, c_B. At both ends the identical
    # handles have already been eliminated. The determinant here
    # is the Schur form of P_A P_B - D_a D_b.
    vals=[(z,1),(zz-(t-1-via)*q2,z)]
    if via: vals.append((z,1))
    vals.extend(((z,1),(zz-(t-1)*q2,z),(B,Bd)))
    old,cur,prevden=1,A,Ad
    neg+=cur<0
    for num,den in vals:
        old,cur,prevden=cur,num*cur-q2*prevden*den*old,den
        neg+=(cur<0)!=(old<0)
    return neg

def certify(n,t,k,d,via,p,cl,ch,bits,center):
    Q=1<<bits
    # Aim to certify ratio >= 200, but only report it if the actual
    # isolating endpoints imply it. Relative accuracy elsewhere is
    # unnecessary, even for gaps many orders below machine epsilon.
    w=max(2,(100*ch*Q+(1<<p)-1)>>p)
    a,b=center-w,center+w
    ct=lambda m:count(t,k,d,via,m,bits)
    if a>0 and ct(a)==ct(b)==1:
        # Produce two disjoint isolations, not just two separating signs.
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
            # Counts at (m,a,b,16Q) = (2,1,1,0); the last follows
            # from rho^2 <= n-1. Thus the gap is greater than (b-a)/Q.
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
        a,b,rec,iv=min(near,key=lambda r:r[1])
        print("closest refined:",rec,iv,"ratio * 10^6 bounds",
              math.floor(10**6*a),math.ceil(10**6*b),flush=True)

for n in range(38,200,2):
    j=next(j for end,j in runs if n<=end)
    p,cl,ch=comparator(n,j)
    seen=set()
    for t in range(2,13):
        s=(n-t*(t+3))//2-1
        for k in range(s+1):
            d=s-k
            # Longest chain between branch vertices is at most max(d,6);
            # two prior matched heads of size <=10 would need length >=n-19.
            assert max(d,6)<n-19
            bits=min(p+4,max(49,math.ceil(d*math.log2(max(2,k-1)))+36))
            center=None
            for via in (0,1):
                key=code(t,k,d,via)
                if key in seen:
                    stats["duplicate"]+=1
                    continue
                seen.add(key)
                if center is None: center=limb_radius(t,k,d,bits)
                rec=(n,t,k,d,via,j)
                res=certify(n,t,k,d,via,p,cl,ch,bits,center)
                if res is None:
                    stats["coarse ratio >=200"]+=1
                else:
                    a,b,iv=res
                    stats["refined loss" if a>1 else "potential win"]+=1
                    near.append((a,b,rec,iv))
                    if a<=1: print("CANDIDATE",rec,iv,(p,cl,ch),flush=True)
    if n%10==0 or n==198: summary(n)
    if time.monotonic()-start>258:
        summary(n)
        break
```
