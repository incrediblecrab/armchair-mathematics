```python
from pathlib import Path
from math import comb
from fractions import Fraction as F
from functools import cache
import numpy as np
import time
from collections import Counter

print("previous engine accessible:", Path("/home/runner/work/_temp/w/schett7_toojsmiq/engine.py").is_file(), flush=True)
tic=time.monotonic()

@cache
def num(a,b):
    if a+b==0: return {(0,0):1}
    f=num(a-1,b) if a else num(0,b-1)
    terms=((0,0,1),(2,0,1),(1,1,4)) if a else ((0,1,1),(2,1,1),(1,0,1))
    out={}
    for (q,h),v in f.items():
        for d,e,c in terms:
            z=q+d,h+e
            out[z]=out.get(z,0)+c*v
    return out

@cache
def ser(a,b,q,h,extra=0):
    if q<0 or h<0 or h>a+b: return 0
    z=2*(a+b)+extra
    if not z: return int(q==h==0)
    return sum(c*comb((q-d)//2+z-1,z-1) for (d,e),c in num(a,b).items()
               if e==h and d<=q and (q-d)%2==0)

@cache
def ac(k,h,j,r,H):
    q=r-j
    A=ser(k-h,h+j,q,H)
    if not j: return A,0
    C=q*A-j*(2*ser(k-h,h+j-1,q-2,H-1,2)+ser(k-h,h+j-1,q-1,H,2)+4*ser(k-h,h+j,q-2,H,1))
    return A,C

def can(par,k):
    lo=max(1,2*k-1)
    return lo+((par-lo)&1)

@cache
def layout(K,par):
    return [(k,h,n) for k in range(1,K+1) for h in range(par,k+1,2) for n in range(K-k+1)]

@cache
def matrix(K,par,r):
    old=layout(K,par)
    pre=par^(r&1)
    new=layout(K,pre)
    ix={t:i for i,t in enumerate(old)}
    T=np.zeros((len(new)+int(pre==0),len(old)),dtype=object)
    rr=0
    groups=[(k,h,K-k+1) for k,h,n in new if not n]
    if pre==0: groups.append((0,0,1))
    for k,h,size in groups:
        p0=can(pre,k) if k else 0
        block=T[rr:rr+size]
        for j in range(max(0,1-k),min(r,K-k)+1):
            l=k+j
            q=r-j
            for H in range(par,l+1,2):
                A,C=ac(k,h,j,r,H)
                if A==0 and C==0: continue
                pos=ix[l,H,0]
                for n in range(size):
                    p=p0+2*n
                    e=p+1-2*k
                    b=(p+r-can(par,l))//2
                    if b<0 or (j and e+q<j): continue
                    if j:
                        val,rem=divmod(comb(e+q-1,j-1)*(e*A+C),j)
                        assert not rem
                    else: val=A
                    for t in range(min(b,K-l)+1):
                        block[n,pos+t]=val*comb(b,t)
        for n in range(1,size):
            block[n:]=block[n:]-block[n-1:-1]
        rr+=size
    return T

def sparse(T):
    return tuple(tuple((int(i),int(v[i])) for i in np.flatnonzero(v)) for v in T)

@cache
def trans(K,par,r,U):
    if not U: return sparse(matrix(K,par,r))
    mats=np.stack([matrix(K,par,r+2*j) for j in range(3*K+1)])
    ret=[]
    for j in range(3*K+1):
        ret.extend(sparse(mats[0]))
        mats=np.diff(mats,axis=0)
    return tuple(ret)

@cache
def tr(K,par,r,U):
    T=trans(K,par,r,U)
    assert all(c>=0 for row in T for i,c in row)
    n=len(layout(K,par^(r&1)))
    stride=n+int(par==(r&1))
    if U:
        # Positive multiples of a row impose identical sign constraints.
        from math import gcd
        def prim(row):
            g=gcd(*(c for i,c in row))
            return tuple((i,c//g) for i,c in row) if g else ()
        x=set(); e=set()
        for j,row in enumerate(T):
            (e if j%stride==n else x).add(prim(row))
        T=tuple(x)+tuple(e)
        n=len(x)
    return T,n,max((sum(c for i,c in row) for row in T),default=1)

@cache
def shift(K,par,m):
    out=[]
    for z,(k,h,n) in enumerate(layout(K,par)):
        lo=max(1,2*k-1,K+7-m)
        b=(lo+((par-lo)&1)-can(par,k))//2
        out.append(tuple((z+t,comb(b,t)) for t in range(min(b,K-k-n)+1)))
    return tuple(out)

def pair(X,A,B):
    ok=np.all(X<=0,axis=0)
    for i,a in enumerate(A):
        if ok[i]:
            for j,b in enumerate(B,len(A)):
                if a<b and ok[j]: return a,b

def mul(T,X,M):
    bound=max(int(X.max()),int(-X.min()))
    bits=2+(M*bound).bit_length()
    mask=(1<<bits)-1
    packed=[sum(int(c)<<(bits*j) for j,c in enumerate(v)) for v in X]
    out=[]
    for row in T:
        val=sum(c*packed[i] for i,c in row)
        a=[]
        for _ in range(X.shape[1]):
            v=val&mask
            if v>mask//2: v-=mask+1
            a.append(v)
            val=(val-v)>>bits
        assert val==0
        out.append(a)
    return np.array(out,dtype=object).reshape(len(T),X.shape[1])

def run(K,maxmass):
    s=K-7; R=K+7
    A=sorted(set(F(1,q) for q in (7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28,30,32,36,40,44,48,55,64,75,90,110,150)))
    B=[F(x) for x in ('1/8','1/6','1/5','1/4','2/7','1/3','3/8','2/5','1/2','3/5','2/3','3/4','1','4/3')]
    terminal=np.zeros((len(layout(K,s)),len(A)+len(B)),dtype=object)
    for i,(k,h,n) in enumerate(layout(K,s)):
        if k==K and not n:
            j=(h-s)//2
            for t,x in enumerate(A+B):
                terminal[i,t]=(1<<100)*(-x.numerator)**j*x.denominator**(3-j)*(1 if t<len(A) else -1)
    todo={0:terminal}
    unresolved_U=[]; bad_empty=[]; counts=Counter(); last=[]
    for m in range(maxmass+1):
        if m not in todo: continue
        X=todo.pop(m); par=(s-m)&1
        fail=[]
        for r in range(1,R+2):
            U=r>=R
            T,n,M=tr(K,par,r,U)
            Y=mul(T,X,M); N=Y[:n]; E=Y[n:]
            pre=par^(r&1)
            if len(E) and (U or m+r>=R) and not pair(E,A,B):
                bad_empty.append((m,r))
            if not U and m+r<R:
                H=shift(K,pre,m+r)
                N=mul(H,N,max(sum(c for i,c in row) for row in H))
            ab=pair(N,A,B)
            if m==0: last.append((r,tuple(map(str,ab)) if ab else None))
            if ab:
                counts["closed"]+=1
                continue
            if U:
                unresolved_U.append((m,r))
                continue
            fail.append(r)
            # One positive normalization per entire transfer matrix.
            # Upward rounding preserves an upper bound for both signed tests.
            norm=comb(2*K+r-1,r)
            V=-((-Y[:n])//norm)
            if m+r in todo: np.maximum(todo[m+r],V,out=todo[m+r])
            else: todo[m+r]=V
        if m==0: print("K",K,"last block pairs",last,flush=True)
        print("K",K,"mass",m,"unresolved small",fail,"unbounded failures so far",len(unresolved_U),"empty failures",len(bad_empty),"time",round(time.monotonic()-tic,1),flush=True)
    print("summary",K,"closed groups",dict(counts),"unresolved tails",unresolved_U[:40],"empty",bad_empty[:40],"frontier",sorted(todo),flush=True)

for K in (7,8):
    run(K,24)
```
