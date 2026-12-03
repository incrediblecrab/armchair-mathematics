```python
from fractions import Fraction as Q
from math import comb, gcd, isqrt
from functools import lru_cache
from bisect import bisect_right
from collections import Counter
import time
import mpmath as mp
import numpy as np
import sympy as sp

F = [(1,0,0,0,1,-1,1), (1,0,-1,0,0,0,1), (1,0,0,0,-1,0,1),
     (1,0,0,0,1,0,1), (1,0,-1,-1,0,1,1)]
T=1<<56
K=384
mp.mp.dps=75
small=(3,5,7,11,13,17)
large=list(map(int,sp.primerange(19,K+1)))
assert 19*23>K

def floor(a): return a.numerator//a.denominator
def ceil(a): return -floor(-a)
def atan0(q):
    a=sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(32))
    return a,a+q**65/65
a,b=atan0(Q(1,5)); c,d=atan0(Q(1,239))
pl,pu=16*a-4*d,16*b-4*c
P0,P1=floor(T*pl),ceil(T*pu)
def angle(A,B):
    assert B>0
    q=Q(min(abs(A),B),max(abs(A),B))
    if q<=Q(1,2):
        a,b=atan0(q)
    else:
        u,v=atan0((1-q)/(1+q))
        a,b=pl/4-v,pu/4-u
    if B>abs(A): a,b=pl/2-b,pu/2-a
    if A<0: a,b=pl-b,pu-a
    return floor(T*a)-16,ceil(T*b)+16
def ln(q):
    u=1-q
    v=-sum(u**j/j for j in range(1,41))
    return v-u**41/(41*q),v
def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c

def embeddings(f):
    E=[]
    for rev in (False,True):
        v=f[::-1] if rev else f
        df=[(6-i)*t for i,t in enumerate(v[:-1])]
        for w in sorted(np.roots(v),key=abs):
            if w.imag<=0 or abs(w)>.96: continue
            z=mp.mpc(w.real,w.imag)
            for _ in range(5): z-=mp.polyval(v,z)/mp.polyval(df,z)
            A,B=int(mp.nint(T*z.real)),int(mp.nint(T*z.imag))
            C=(A,B)
            cp=[(1,0)]
            for _ in range(6): cp.append(mul(cp[-1],C))
            cs=[tuple(sum(v[6-i]*comb(i,j)*T**(6-i)*cp[i-j][l]
                          for i in range(j,7)) for l in (0,1)) for j in range(7)]
            assert sum(4**j*(abs(a)+abs(b)) for j,(a,b) in enumerate(cs)
                       if j!=1)<4*max(map(abs,cs[1]))
            D=isqrt(A*A+B*B)
            rl,ru=Q(D-4,T),Q(D+5,T)
            r=Q(ceil(10000*ru),10000)
            assert Q(1,2)<rl<ru<=r<=Q(961,1000)
            ang=angle(A,B)
            lm=(floor(T*ln(rl)[0]),ceil(T*ln(ru)[1]))
            E.append((rev,C,r,lm,ang))
    assert not E[0][0] and any(v[0] for v in E)
    return E

@lru_cache(None)
def divisors(S):
    ds=[(1,1)]
    for p in S: ds += [(d*p,-v) for d,v in ds if d*p<=K]
    return ds
def make_nodes(H):
    labels=[(0,0,(),1)]
    step=[1]
    for h in range(1,H):
        masks=[()]
        for p in small:
            if h*p>K: break
            extra=[S+(p,) for S in masks]
            masks=extra if h%p==0 else masks+extra
        for S in masks:
            M=h
            for p in S: M*=p-1
            for p in sp.factorint(h):
                if p>2 and p not in S: M*=int(p)-1
            for sig in ((-1,1) if h%2 else (-1,)):
                for sign in (-1,1):
                    labels.append((h,sig,S,sign));step.append(M)
    return labels,step

def model(E,H,labels):
    rev,C,r,lm,ang=E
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
    q=r**H
    tail=ceil(T*q/((1-q)*(1-q*q)))
    @lru_cache(None)
    def box(i):
        h,sig,S,sign=labels[i]
        if h==0: return (-tail,tail,-tail,tail)
        ds=divisors(S)
        v=logs[sig]
        x,y=(sign*sum(u*v[h*d][j] for d,u in ds if h*d<=K) for j in (0,1))
        a,b,c,d=x-err,x+err,y-err,y+err
        for p in large:
            if h*p>K: break
            dx,dy=(-sign*sum(u*v[h*p*k][j] for k,u in ds if h*p*k<=K)
                   for j in (0,1))
            if h%p==0: a+=dx;b+=dx;c+=dy;d+=dy
            else:
                a+=min(0,dx); b+=max(0,dx); c+=min(0,dy); d+=max(0,dy)
        return a,b,c,d
    return box

def gap_bound(E):
    q=min(e[2] for e in E if e[0])
    low=1-q**81/(1-q*q)
    for d in range(1,81,2): low*=1-q**d
    assert low>0
    g=2
    while q**g>=low**2: g+=2
    return min(g-2,664)

def admissible(box1,box2,embedding,g):
    a,b,c,d=(p+q for p,q in zip(box1,box2))
    rev,_,_,lm,ang=embedding
    if rev:
        l,u=sorted((g*lm[0],g*lm[1]))
        if a>u or b<l: return False
        l,u=sorted((g*ang[0],g*ang[1]))
        c-=u;d-=l
    elif a>0 or b<0: return False
    # True target imaginary displacement is an odd k*pi.
    # |k|<2048 from g<=664 and |log Phi|<=r/((1-r)(1-r^2)).
    slop=2048*(P1-P0)
    k=-((-(c-slop))//P0)
    if not k%2: k+=1
    return k*P0<=d+slop

def run(f):
    E=embeddings(f)
    H=1
    while E[0][2]**H>Q(1,32): H+=1
    labels,step=make_nodes(H)
    models=[model(e,H,labels) for e in E]
    boxes=[models[0](i) for i in range(len(labels))]
    idx=sorted(range(len(boxes)),key=lambda i:-boxes[i][3])
    negtop=[-boxes[i][3] for i in idx]
    G=gap_bound(E)
    counts=Counter()
    examples=[]
    for t in range(1,2*(-negtop[0])//P0+1,2):
        for k,i in enumerate(idx):
            a,b,c,d=boxes[i]
            if 2*d<t*P0: break
            end=bisect_right(negtop,d-t*P0)
            for j in idx[k:end]:
                aa,bb,cc,dd=boxes[j]
                if a+aa>0 or b+bb<0 or c+cc>t*P1: continue
                counts["first box pairs"]+=1
                div=gcd(step[i],step[j])
                if div%2: div*=2
                if div>G: continue
                counts["totient-compatible pairs"]+=1
                for sg in (-1,1):
                    for gap in range(div,G+1,div):
                        g=sg*gap
                        if all(admissible(M(i),M(j),e,g) for M,e in zip(models[1:],E[1:])):
                            counts["surviving signed-gap triples"]+=1
                            if len(examples)<4: examples.append((labels[i],labels[j],g))
    print("F:",f,"embeddings (reciprocal,r):",[(e[0],str(e[2])) for e in E],
          "max gap:",G,"counts:",dict(counts),"examples:",examples,flush=True)
    for m in models: m.cache_clear()
    return counts["surviving signed-gap triples"]

start=time.monotonic()
unresolved=[f for f in F if run(f)]
print("Unresolved representatives after coupled conjugate and totient tests:",unresolved)
print("Elapsed:",round(time.monotonic()-start,1))
```
