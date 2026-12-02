```python
from pathlib import Path
src = r'''
from collections import Counter
from functools import cache
from itertools import accumulate
from math import prod
import numpy as np
import pickle, time

@cache
def parts(n, cap=100):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(1,min(cap,n)+1) for p in parts(n-i,i))

@cache
def conj(p):
    return tuple(sum(x>=j for x in p) for j in range(1,max(p,default=0)+1))

@cache
def cells(p):
    return {(r,j):(w-j-1,conj(p)[j]-r-1) for r,w in enumerate(p) for j in range(w)}

@cache
def c(p):
    return Counter((a,l+1) for a,l in cells(p).values())

def vertical(p,v):
    return len(p)>=len(v) and all(x-(v[i] if i<len(v) else 0) in (0,1) for i,x in enumerate(p))

def psi(p,v):
    cp,cv=cells(p),cells(v)
    new=cp.keys()-cv.keys()
    rows={r for r,j in new}
    cols={j for r,j in new}
    f=Counter()
    for r,j in cv:
        if j in cols and r not in rows:
            a,l=cp[r,j]; b,m=cv[r,j]
            f[a,l+1]+=1; f[b+1,m]+=1
            f[a+1,l]-=1; f[b,m+1]-=1
    return f

@cache
def gauss(n,r):
    if r in (0,n): return (1,)
    assert 0<r<n
    a,b=gauss(n-1,r-1),gauss(n-1,r)
    z=[0]*(r*(n-r)+1)
    for i,x in enumerate(a): z[i]+=x
    for i,x in enumerate(b): z[i+r]+=x
    return tuple(z)

@cache
def hl(p,v):
    cp,cv=conj(p)+(0,),conj(v)
    out=np.array([1],dtype=object)
    for j in range(len(cp)-1):
        m=cp[j]-cp[j+1]; u=cp[j]-(cv[j] if j<len(cv) else 0)
        if u not in (0,m):
            out=np.convolve(out,np.array(gauss(m,u),dtype=object))
    return out

one=np.ones((1,1),dtype=object)
def times(A,fs):
    for (a,b),e in fs.items():
        assert e>=0 and a+b>0
        for _ in range(e):
            x,y=A.shape
            z=np.zeros((x+a,y+b),dtype=object)
            z[:x,:y]=A; z[a:,b:]-=A
            A=z
    return A

def plus(A,B,sgn):
    if A is None: return B.copy() if sgn==1 else -B
    x,y=A.shape; u,v=B.shape
    if u>x or v>y:
        z=np.zeros((max(x,u),max(y,v)),dtype=object); z[:x,:y]=A; A=z
    if sgn==1: A[:u,:v]+=B
    else: A[:u,:v]-=B
    return A

def divide(A,fs):
    for (a,b),e in fs.items():
        for _ in range(e):
            x,y=A.shape
            assert x>a and y>b
            u,v=a,b
            while u<x and v<y:
                A[u:,v:] += A[:x-u,:y-v]
                u*=2; v*=2
            assert (not a or not np.any(A[x-a:,:])) and (not b or not np.any(A[:,y-b:]))
            A=A[:x-a,:y-b].copy()
    i,j=np.nonzero(A)
    assert len(i)
    return A[:max(i)+1,:max(j)+1].copy()

def build(N):
    P={():{():one}}
    data={}
    for n in range(1,N+1):
        for lam in parts(n):
            r=len(lam); nu=tuple(x-1 for x in lam if x>1)
            assert not any(psi(lam,nu).values())
            f=c(lam).copy(); f.subtract(c(nu))
            assert not (-f)
            terms=[]
            den=Counter()
            for beta in parts(n):
                if beta==lam or not vertical(beta,nu): continue
                assert beta<lam and beta in P
                g=c(lam).copy(); g.subtract(c(beta)); g.update(psi(beta,nu))
                terms.append((beta,g))
                den |= -g
            main={}
            for v,A in P[nu].items():
                for mu in parts(n):
                    if not vertical(mu,v): continue
                    w=hl(mu,v)
                    V=A if len(w)==1 else np.array([np.convolve(row,w) for row in A],dtype=object)
                    main[mu]=plus(main.get(mu),V,1)
            result={mu:times(A,f+den) for mu,A in main.items()}
            for beta,g in terms:
                u=g.copy(); u.update(den)
                assert not (-u)
                for mu,A in P[beta].items():
                    result[mu]=plus(result.get(mu),times(A,+u),-1)
            P[lam]={}
            for mu,A in result.items():
                if not A.any(): continue
                B=divide(A,den)
                P[lam][mu]=B
                if mu!=lam:
                    data[lam,mu]=[(int(i),int(j),int(B[i,j])) for i,j in zip(*np.nonzero(B))]
            assert np.array_equal(P[lam][lam],times(one,c(lam)))
            # Section 2.6, evaluated without any interpolation.
            q,t,u=3,2,2**(n+1)
            from fractions import Fraction
            def evalB(A):
                return sum(sum(x*t**j for j,x in enumerate(row))*q**i for i,row in enumerate(A))
            lhs=sum(evalB(A)*Fraction(t**sum(i*x for i,x in enumerate(mu))*
                         prod(1-Fraction(u,t**j) for j in range(len(mu))),
                         prod(1-t**j for m in Counter(mu).values() for j in range(1,m+1)))
                    for mu,A in P[lam].items())
            assert lhs==prod(t**r-q**j*u for r,j in cells(lam))
        print("size",n,"cumulative strict pairs",len(data),flush=True)
    return data

if __name__=="__main__":
    start=time.monotonic()
    data=build(10)
    assert len(data)==1581
    with open("chamber_B10.pkl","wb") as w: pickle.dump(data,w)
    print("terms",sum(map(len,data.values())),"max |b|",max(abs(b) for B in data.values() for _,_,b in B),
          "seconds",round(time.monotonic()-start,2))
'''
Path("chamber_build.py").write_text(src)
exec(compile(src,"chamber_build.py","exec"))
```
