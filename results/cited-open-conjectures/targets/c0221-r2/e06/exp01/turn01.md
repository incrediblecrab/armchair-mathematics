```python
from pathlib import Path
src = r'''
from functools import lru_cache
from itertools import product
from math import prod, factorial
from fractions import Fraction
import numpy as np

P = 65537

def shapes(N):
    return [(a,b,c,N-a-b-c)
            for a in range(N,0,-1) for b in range(min(a,N-a),0,-1)
            for c in range(min(b,N-a-b),0,-1) if 0 <= N-a-b-c <= c]

def sources(L):
    N=sum(L)
    out=[]
    def descend(rows):
        if len(rows[-1])==1:
            pat=tuple(reversed(rows))
            sizes=[0]+list(map(sum,pat))
            w=tuple(sizes[k+1]-sizes[k] for k in range(4))
            if tuple(t%3 for t in w)==(0,0,1,2):
                out.append((pat,w))
            return
        a=rows[-1]
        k=len(a)
        for b in product(*(range(a[i+1],a[i]+1) for i in range(k-1))):
            if (sum(a)-sum(b))%3==(0,0,1,2)[k-1]:
                descend(rows+[b])
    descend([L])
    return sorted(out)

def partner(t):
    x=t[0][0]; u,v=t[1]
    return ((u+v-x,),)+t[1:]

def orbits(S,sg):
    O=[]
    for t,w in S:
        s=partner(t)
        if t>s: continue
        x=t[0][0]; u,v=t[1]
        sig=sg*(-1)**v
        if s==t:
            if sig==1: O.append(((t,1),))
        else:
            O.append(((t,1),(s,sig*(factorial(u-x)//factorial(x-v)))))
    return O

def engine(L,p):
    top=L+(0,)
    @lru_cache(None)
    def frac(a,b):
        if p: return a*pow(b,-1,p)%p
        return Fraction(a,b)
    def inter(a,b):
        return all(a[i]>=v>=a[i+1] for i,v in enumerate(b))
    @lru_cache(None)
    def opts(a,b,h):
        # Lower one entry of a; h is the already-lowered index of b, or -1.
        low=tuple(x-(i==h) for i,x in enumerate(b))
        ans=[]
        for i,v in enumerate(a):
            if not v or (i+1<len(a) and v==a[i+1]): continue
            c=a[:i]+(v-1,)+a[i+1:]
            if not inter(c,low): continue
            z=v-i
            num=prod(z-y+k for k,y in enumerate(b) if k!=h)
            den=prod(z-y+k for k,y in enumerate(a) if k!=i)
            if num: ans.append((i,c,frac(num,den)))
        return ans
    @lru_cache(60000)
    def step(t,j):
        def rec(k,h,rows,f):
            if k==4:
                if inter(top,rows[-1]): yield (rows,f)
                return
            for i,c,g in opts(t[k],t[k-1] if k else (),h):
                yield from rec(k+1,i,rows+(c,),f*g%p if p else f*g)
        return tuple(rec(j,-1,t[:j],1))
    return step

def raw(L,p):
    S=sources(L)
    step=engine(L,p)
    cols={}
    for t,w in S:
        C={}
        for j in range(4):
            vec={t:1}
            for d in range(1,3*(w[j]//3)+1):
                nv={}
                for a,x in vec.items():
                    for b,y in step(a,j):
                        nv[b]=nv.get(b,0)+x*y
                vec={a:y%p for a,y in nv.items() if y%p} if p else {a:y for a,y in nv.items() if y}
                if d%3==0:
                    e=w[j]-d
                    for a,y in vec.items():
                        # Distinct j give distinct output weights for a fixed input.
                        assert a not in C
                        C[a]=(y,e*y%p if p else e*y)
        cols[t]=C
    return S,cols

def block(S,cols,sg,p):
    O=orbits(S,sg)
    rows=sorted({a for orb in O for t,_ in orb for a in cols[t]})
    idx={a:i for i,a in enumerate(rows)}
    A=np.zeros((len(rows),len(O)),dtype=np.int64 if p else object)
    B=A.copy()
    for c,orb in enumerate(O):
        for t,h in orb:
            if p: h%=p
            for a,(x,y) in cols[t].items():
                i=idx[a]
                A[i,c]+=h*x
                B[i,c]+=h*y
    if p: A%=p; B%=p
    return A,B,rows,O

def piv(M,p=P):
    H=M.copy()%p
    nr,nc=H.shape
    perm=list(range(nr)); I=[]; J=[]; det=1
    for j in range(nc):
        k=len(I)
        ix=np.flatnonzero(H[k:,j])
        if not len(ix): continue
        u=k+int(ix[0])
        if k!=u:
            H[[k,u],j:]=H[[u,k],j:]
            perm[k],perm[u]=perm[u],perm[k]
        v=int(H[k,j]); det=det*v%p
        I.append(perm[k]); J.append(j)
        ii=np.flatnonzero(H[k+1:,j])+k+1
        if len(ii):
            factors=H[ii,j]*pow(v,-1,p)%p
            H[ii,j:]=(H[ii,j:]-factors[:,None]*H[k,j:])%p
    return I,J,det
'''
path=Path("gharm_gt_exp1.py")
with path.open("x") as f: f.write(src)
exec(src)
import time
for N in (9,12,15,18):
    dims=[(len(orbits(sources(L),s)),L,s) for L in shapes(N) for s in (1,-1)]
    print("inventory N, shapes, largest sign block, total columns:",N,len(shapes(N)),max(dims),sum(d[0] for d in dims))
t0=time.monotonic()
for L in shapes(9):
    S,C=raw(L,P)
    res=[]
    for sg in (1,-1):
        A,B,_,_=block(S,C,sg,P)
        r=len(piv(A)[1])
        rr=[len(piv((A+q*B)%P)[1]) for q in (1,2)] if r<A.shape[1] else []
        res.append((A.shape[1],r,rr))
    print("screen",L,res)
print("seconds",round(time.monotonic()-t0,2))
```
