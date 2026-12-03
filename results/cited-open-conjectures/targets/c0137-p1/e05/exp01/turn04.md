```python
from fractions import Fraction as Q
from math import comb, isqrt
from itertools import product
from bisect import bisect_right
import time
import mpmath as mp
import numpy as np
import sympy as sp

# For the 21 remaining sextics, test opposition directly: two logarithms
# must differ by an odd multiple of pi*i, with real difference exactly 0.
F = [
 (1,-2,2,-2,2,-1,1), (1,-1,0,1,0,0,1), (1,-1,0,-1,1,0,1),
 (1,-1,1,0,1,0,1), (1,0,0,-1,1,-1,1), (1,0,0,0,1,-1,1),
 (1,0,-1,0,0,0,1), (1,0,0,0,-1,0,1), (1,0,0,0,1,0,1),
 (1,0,1,-1,0,0,1), (1,0,1,0,0,0,1), (1,0,2,0,1,0,1),
 (1,0,-1,-1,0,1,1)]
T = 1 << 52
K = 384
small = (3,5,7,11,13,17)
large = list(map(int, sp.primerange(19,K+1)))
assert 19*23 > K
mp.mp.dps = 65

def floor(q):
    return q.numerator//q.denominator
def ceil(q):
    return -floor(-q)

def atan_bounds(q):
    a=sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(24))
    return a,a+q**49/49
a,b=atan_bounds(Q(1,5))
c,d=atan_bounds(Q(1,239))
PI0,PI1=floor(T*(16*a-4*d)),ceil(T*(16*b-4*c))

def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c

def root_disk(f):
    v=min((w for w in np.roots(f) if w.imag>0),key=abs)
    z=mp.mpc(v.real,v.imag)
    df=[(6-i)*t for i,t in enumerate(f[:-1])]
    for _ in range(5):
        z-=mp.polyval(f,z)/mp.polyval(df,z)
    C=(int(mp.nint(T*z.real)),int(mp.nint(T*z.imag)))
    cp=[(1,0)]
    for _ in range(6):
        cp.append(mul(cp[-1],C))
    h=[tuple(sum(f[6-i]*comb(i,j)*T**(6-i)*cp[i-j][l] for i in range(j,7))
             for l in (0,1)) for j in range(7)]
    assert sum(4**j*(abs(a)+abs(b)) for j,(a,b) in enumerate(h)
               if j!=1) < 4*max(map(abs,h[1]))
    r=Q(ceil(Q(1000*(isqrt(C[0]**2+C[1]**2)+5),T)),1000)
    assert r<1
    return C,r

def nodes(f):
    C,r=root_disk(f)
    pw=[(T,0)]
    for _ in range(K):
        a,b=mul(pw[-1],C)
        pw.append((a//T,b//T))
    err=7*K**3+ceil(T*r**(K+1)*((K+1)-K*r)/(1-r)**2)
    logs={}
    for sig in (-1,1):
        logs[sig]=[(0,0)]+[
            tuple(-sum(((sig if j%2 else 1)*pw[t*j][l])//j
                       for j in range(1,K//t+1)) for l in (0,1))
            for t in range(1,K+1)]
    H=1
    while r**H>Q(1,32):
        H+=1
    q=r**H
    # Uniform whole-log bound for all h >= H, summing over odd divisors.
    tail=ceil(T*q/((1-q)*(1-q*q)))
    out=[((0,0),(),tail,("h>=",H))]
    for h in range(1,H):
        masks=[((),[(1,1)])]
        for p in small:
            if h*p>K:
                break
            extra=[(S+(p,),ds+[(d*p,-v) for d,v in ds if h*d*p<=K])
                   for S,ds in masks]
            masks=extra if h%p==0 else masks+extra
        for sig in ((-1,1) if h%2 else (-1,)):
            v=logs[sig]
            for S,ds in masks:
                bx,by=(sum(u*v[h*d][j] for d,u in ds) for j in (0,1))
                opts=[]
                for p in large:
                    if h*p>K:
                        break
                    dx,dy=(-sum(u*v[h*p*d][j] for d,u in ds if h*p*d<=K)
                           for j in (0,1))
                    if h%p==0:
                        bx+=dx; by+=dy
                    elif dx or dy:
                        opts.append((dx,dy))
                for sign in (-1,1):
                    out.append(((sign*bx,sign*by),
                                tuple((sign*dx,sign*dy) for dx,dy in opts),
                                err,(h,sig,S,sign)))
    return out,r,H

def bounds(node):
    (x,y),opts,e,_=node
    return (x-e+sum(min(0,a) for a,b in opts),
            x+e+sum(max(0,a) for a,b in opts),
            y-e+sum(min(0,b) for a,b in opts),
            y+e+sum(max(0,b) for a,b in opts))

dirs=((1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2))
def split(A,B,t,states,limit):
    (x,y),v,e,_=A
    (xx,yy),w,ee,_=B
    x+=xx; y+=yy; e+=ee
    v=sorted(v+w,key=lambda v:max(map(abs,v)),reverse=True)
    lo=[-e-x,t*PI0-e-y]
    hi=[ e-x,t*PI1+e-y]
    targets=[]
    for a,b in dirs:
        u0,u1=sorted((a*lo[0],a*hi[0]))
        v0,v1=sorted((b*lo[1],b*hi[1]))
        targets.append((u0+v0,u1+v1))
    # need[i] encloses permitted prefix sums after allowing all undecided
    # primes; nonintersection in even one projection is an exact rejection.
    need=[None]*(len(v)+1)
    need[-1]=targets
    for i in range(len(v)-1,-1,-1):
        dx,dy=v[i]
        need[i]=[]
        for (u,w),(a,b) in zip(need[i+1],dirs):
            c=a*dx+b*dy
            need[i].append((u-max(0,c),w-min(0,c)))
    stack=[(0,0,0)]
    while stack:
        i,x,y=stack.pop()
        states[0]+=1
        if states[0]>limit:
            return "budget"
        if not all(u<=a*x+b*y<=w for (a,b),(u,w) in zip(dirs,need[i])):
            continue
        if i==len(v):
            return "overlap"
        dx,dy=v[i]
        stack.extend(((i+1,x,y),(i+1,x+dx,y+dy)))
    return None

def test(f):
    S,r,H=nodes(f)
    boxes=[bounds(v) for v in S]
    idx=sorted(range(len(S)),key=lambda i:-boxes[i][3])
    negtop=[-boxes[i][3] for i in idx]
    # The set is sign-symmetric: differences may be treated as sums,
    # and positive odd multiples suffice. It also covers conjugates of F(-x).
    states=[0]
    shortlisted=0
    for t in range(1,2*(-negtop[0])//PI0+1,2):
        for k,i in enumerate(idx):
            a,b,c,d=boxes[i]
            if 2*d<t*PI0:
                break
            end=bisect_right(negtop,d-t*PI0)
            for j in idx[k:end]:
                aa,bb,cc,dd=boxes[j]
                if a+aa>0 or b+bb<0 or c+cc>t*PI1:
                    continue
                shortlisted+=1
                reason=split(S[i],S[j],t,states,150000)
                if reason:
                    return str(r),H,len(S),shortlisted,states[0],(reason,t,S[i][3],S[j][3])
    return str(r),H,len(S),shortlisted,states[0],None

start=time.monotonic()
excluded=0
unresolved=[]
for f in F:
    row=test(f)
    weight=1+int(any(f[j] for j in (1,3,5)))
    if row[-1] is None:
        excluded+=weight
    else:
        unresolved.append(f)
    print(f,"r,H,nodes,box pairs,DFS states,result:",row,flush=True)
print("Additional all-index exclusions:",excluded,"of 21")
print("Unresolved representatives:",unresolved,"elapsed",round(time.monotonic()-start,1))
```
