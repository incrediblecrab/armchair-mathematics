```python
from math import comb, factorial, gcd, isfinite, isqrt
from fractions import Fraction
from functools import cache, lru_cache, reduce
from collections import Counter
import time
import numpy as np
import sympy as sp

# Subdivide exactly the finite-field orthants that failed a single
# separator. On an integer interval [N,N+w], w>=A, use the probability
# weights C(x,i)C(w-x,A-i)/C(w,A) for x=n-N. For smaller widths use
# point evaluations. On a tail use C(n-N,i). No field or size cutoff
# is implicit in a successful box certificate.
@cache
def G(q,i,j):
    return 1 if j in (0,i) else G(q,i-1,j-1)+q**j*G(q,i-1,j)

@cache
def J(d):
    return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))

def ax(f,g,w):
    if w:
        for i,b in enumerate(g):
            f[i]+=w*b

def gap(f,g,d,top,w):
    assert d>0
    if not d%2:
        w=-w
    for b,y in enumerate(J(d-int(top))):
        for j,z in enumerate(g):
            f[b+j]+=w*y*z

@cache
def mix(q,i,k):
    if not i+k:
        return (1,)
    rows=[[0]*(j//2+1) for j in range(i+k)]
    for j in range(i+1):
        for z in range(k+1-(j==i)):
            ax(rows[j+z],mix(q,j,z),G(q,i,j)*comb(k,z))
    f=[0]*((i+k)//2+1)
    for j,row in enumerate(rows):
        gap(f,row,i+k-j,False,1)
    return tuple(f)

def tensor(q,a,s,h):
    r=a+s+h
    @cache
    def core(R,top,b,I):
        f=[0]*((R-int(top))//2+1)
        for i in range(I+1):
            gap(f,mix(q,i,b),R-i-b,top,G(q,a,i))
        return f
    def base(R,top,p,z):
        I=a if p<s and z<h else a-1-max(p-s,0)-max(z-h,0)
        return core(R,top,p+z,I)
    def side(K,L,swap):
        rows=[]
        for l in range(L):
            R=a+K+l
            row=[]
            for p in range(K+a):
                f=[0]*(R//2+1)
                for k in range(l+1):
                    P,Z=(k,p) if swap else (p,k)
                    ax(f,base(R,False,P,Z),comb(l,k))
                for k in range(l):
                    gap(f,rows[k][p],l-k,False,comb(l,k))
                row.append(f)
            rows.append(row)
        return rows
    S,T=side(s,h,False),side(h,s,True)
    out=[]
    for p in range(s+a):
        row=[]
        for z in range(h+a):
            f=list(base(r,True,p,z))
            if z<h:
                gap(f,S[z][p],h-z,True,1)
            if p<s:
                gap(f,T[p][z],s-p,True,1)
            row.append(tuple(f))
        out.append(row)
    return out

@cache
def controls(A,N,M):
    if M is None:
        return tuple(tuple(comb(N,p-i) if p>=i else 0 for p in range(A+1))
                     for i in range(A+1))
    w=M-N
    if w<A:
        return tuple(tuple(comb(N+i,p) for p in range(A+1)) for i in range(w+1))
    den=factorial(A)
    return tuple(tuple(sum(comb(N,p-k)*comb(w,k)*comb(i,k)*(den//comb(A,k))
                           for k in range(min(i,p)+1)) for p in range(A+1))
                 for i in range(A+1))

def apply(T,N,M):
    out=[]
    for weights in controls(len(T)-1,N,M):
        row=[[0]*len(T[0][0]) for _ in T[0]]
        for k,w in enumerate(weights):
            if w:
                for z,f in enumerate(T[k]):
                    ax(row[z],f,w)
        out.append(tuple(map(tuple,row)))
    return tuple(out)

def prim(f):
    g=reduce(gcd,f)
    return tuple(z//g for z in f)

@lru_cache(maxsize=60000)
def roots(f):
    n=len(f)-1
    i=next(i for i,v in enumerate(f) if v)
    k=max(i for i,v in enumerate(f) if v)
    if f[i]<0 or f[k]<0:
        return ()
    g=f[i:k+1]
    M=max(map(abs,g))
    rr=np.roots([b/M for b in reversed(g)]) if k>i else []
    if any(z.real>=0 or abs(z.imag)>1e-6*max(1,-z.real) for z in rr):
        return ()
    return (0.,)*i+tuple(sorted(-float(z.real) for z in rr))+(float("inf"),)*(n-k)

def certificate(U,ntail,mtail):
    # U indexed by m then n. Tail control 0 has weight one. Bounded
    # controls sum to one, so require strict signs at EVERY bounded
    # control paired with index 0 on each unbounded axis.
    need=set()
    allf=set()
    for j,row in enumerate(U):
        for i,f in enumerate(row):
            strict=(not ntail or i==0) and (not mtail or j==0)
            if not any(f):
                if strict:
                    return None
                continue
            g=prim(f)
            if strict:
                if min(g[0],g[-1])<=0:
                    return None
                need.add(g)
            allf.add(g)
    n=len(next(iter(need)))-1
    lo=[0.]*(n-1)
    hi=[float('inf')]*(n-1)
    for f in allf:
        if min(f[0],f[-1])<0:
            return None
        rr=roots(f)
        if not rr:
            return None
        for j in range(n-1):
            lo[j]=max(lo[j],rr[j])
            hi[j]=min(hi[j],rr[j+1])
            if lo[j]>=hi[j]:
                return None
    sep=[]
    for j,(l,u) in enumerate(zip(lo,hi),1):
        if not isfinite(u):
            return None
        for den in (16,256,2**16,2**30,2**60):
            x=Fraction((l+u)/2).limit_denominator(den)
            if x<=0 or (sep and x<=sep[-1]):
                continue
            mon=[(-1)**j*(-x.numerator)**k*x.denominator**(n-k) for k in range(n+1)]
            if all(sum(b*w for b,w in zip(f,mon)) >= int(f in need) for f in allf):
                sep.append(x)
                break
        else:
            return None
    return tuple(sep)

def expandH(g,r):
    return tuple(sum(b*comb(r-1-2*j,k-j) for j,b in enumerate(g)
                     if 0<=k-j<=r-1-2*j) for k in range(r))

def sturm(f):
    P=sp.Poly.from_list(f[::-1],gens=sp.Symbol("t"),domain=sp.ZZ)
    S=P.sqf_part()
    return int(P.degree()),int(S.degree()),int(S.count_roots(-sp.oo,0)),int(S.count_roots(-sp.oo,sp.oo))

def children(N,M,K):
    if M is None:
        cut=max(N+K,4*N)
    else:
        cut=min(M,max(N+1,isqrt(N*M)+1))
    return (N,cut-1),(cut,M)

# Exactly verify the discrete Bernstein change of basis at an interior
# integer, including its normalization factor.
for A,N,w,x in ((5,2,17,7),(9,4,32,14)):
    W=controls(A,N,N+w)
    for p in range(A+1):
        assert sum(comb(x,i)*comb(w-x,A-i)*W[i][p] for i in range(A+1)) == (
            comb(w,A)*factorial(A)*comb(N+x,p))

def cover(q,a,s,h,deadline):
    T=tensor(q,a,s,h)
    @lru_cache(maxsize=64)
    def left(N,M):
        return tuple(zip(*apply(T,N,M)))
    todo=[(s+1,None,h+1,None,0,0)]
    visited=leaves=single=0
    example=[]
    while todo and time.monotonic()<deadline and visited<6000:
        N,M,K,L,dn,dm=todo.pop()
        U=apply(left(N,M),K,L)
        visited+=1
        sep=certificate(U,M is None,L is None)
        if sep is not None:
            leaves+=1
            if len(example)<4:
                example.append((N,M,K,L,sep))
            continue
        if M==N and K==L:
            g=U[0][0]
            cert=sturm(g)
            if cert[1]!=cert[3]:
                hp=expandH(g,a+s+h)
                print("FINITE WITNESS (q,a,s,h,n,m)",(q,a,s,h,N,K),
                      "ascending H*",hp,"Sturm (degree,square-free,negative,whole-line)",
                      sturm(hp),flush=True)
                raise SystemExit
            single+=1
            continue
        if N!=M and (K==L or dn<=dm):
            for l,r in reversed(children(N,M,a+s)):
                todo.append((l,r,K,L,dn+1,dm))
        else:
            for l,r in reversed(children(K,L,a+h)):
                todo.append((N,M,l,r,dn,dm+1))
    return not todo,visited,leaves,single,example

patterns=[(r-s-h,s,h) for r in range(9,18) for s in range(1,r)
          for h in range(s,r-s) if r-s-h>=1]
start=time.monotonic()
for q in (2,4,8,16,64,256):
    stats=Counter()
    unresolved=[]
    worst=None
    for a,s,h in patterns:
        if time.monotonic()-start>235:
            break
        complete,v,l,sg,ex=cover(q,a,s,h,min(start+236,time.monotonic()+12))
        stats['attempted']+=1
        stats['complete']+=int(complete)
        stats['via subdivision']+=int(complete and v>1)
        stats['boxes visited']+=v
        stats['certified leaves']+=l
        stats['singleton Sturm']+=sg
        if complete and (worst is None or v>worst[0]):
            worst=(v,a,s,h,l)
        if not complete:
            unresolved.append((a,s,h,v))
        if (q,a,s,h)==(2,12,1,1):
            print("subdivision example",complete,v,l,"first certified boxes",ex,flush=True)
    print("q",q,dict(stats),"most boxes for completed split",worst,
          "first unresolved",unresolved[:6],"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
```
