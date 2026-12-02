```python
from math import comb, gcd, isfinite
from functools import cache, lru_cache, reduce
from fractions import Fraction
from collections import Counter
import time
import numpy as np
import sympy as sp

# Finite fields: try to certify *all* n>=s+1, m>=h+1 at once.
# In the shifted binomial basis every scalar weight is nonnegative,
# and the weight of the (0,0) coefficient polynomial is always one.
@cache
def G(q,i,j):
    return 1 if j in (0,i) else G(q,i-1,j-1)+q**j*G(q,i-1,j)

@cache
def J(d):
    return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))

def ax(f,g,w):
    if w:
        for j,b in enumerate(g):
            f[j]+=w*b

def gap(f,g,d,top,w):
    assert d>0
    if not d%2:
        w=-w
    for b,y in enumerate(J(d-int(top))):
        for j,z in enumerate(g):
            f[j+b]+=w*y*z

@cache
def mixed(q,i,b):
    if not i+b:
        return (1,)
    rows=[[0]*(k//2+1) for k in range(i+b)]
    for j in range(i+1):
        for l in range(b+1-(j==i)):
            ax(rows[j+l],mixed(q,j,l),G(q,i,j)*comb(b,l))
    f=[0]*((i+b)//2+1)
    for k,row in enumerate(rows):
        gap(f,row,i+b-k,False,1)
    return tuple(f)

def tensor(q,a,s,h):
    r=a+s+h
    @cache
    def core(R,top,b,I):
        f=[0]*((R-int(top))//2+1)
        for i in range(I+1):
            gap(f,mixed(q,i,b),R-i-b,top,G(q,a,i))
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

def shift(T,N):
    out=[]
    for p,row in enumerate(T):
        new=[[0]*len(f) for f in row]
        for k in range(p,min(p+N+1,len(T))):
            w=comb(N,k-p)
            for z,f in enumerate(T[k]):
                ax(new[z],f,w)
        out.append([tuple(f) for f in new])
    return out

def shifted(T,N,M):
    return list(zip(*shift(list(zip(*shift(T,N))),M)))

def value(T,n,m):
    out=[0]*len(T[0][0])
    for p,row in enumerate(T):
        for z,f in enumerate(row):
            ax(out,f,comb(n,p)*comb(m,z))
    return tuple(out)

def prim(f):
    g=reduce(gcd,f)
    return tuple(z//g for z in f) if g else tuple(f)

@lru_cache(maxsize=60000)
def proposals(f):
    n=len(f)-1
    i=next(i for i,x in enumerate(f) if x)
    k=max(i for i,x in enumerate(f) if x)
    if f[i]<0 or f[k]<0:
        return ()
    g=f[i:k+1]
    M=max(map(abs,g))
    rr=np.roots([b/M for b in reversed(g)]) if k>i else []
    if any(z.real>=0 or abs(z.imag)>1e-6*max(1,-z.real) for z in rr):
        return ()
    return (0.,)*i+tuple(sorted(-float(z.real) for z in rr))+(float("inf"),)*(n-k)

def separators(base,others):
    n=len(base)-1
    if min(base[0],base[-1])<=0:
        return None
    fs={prim(f) for f in others if any(f)}
    fs.add(prim(base))
    L=[0.]*(n-1)
    U=[float("inf")]*(n-1)
    for f in fs:
        if f[0]<0 or f[-1]<0:
            return None
        rr=proposals(f)
        if not rr:
            return None
        for j in range(n-1):
            L[j]=max(L[j],rr[j])
            U[j]=min(U[j],rr[j+1])
            if L[j]>=U[j]:
                return None
    cert=[]
    for j,(l,u) in enumerate(zip(L,U),1):
        if not isfinite(u):
            return None
        # Prefer the smallest denominator that already proves the sign.
        for D in (8,64,1024,10**6,10**12):
            x=Fraction((l+u)/2).limit_denominator(D)
            if x<=0 or (cert and x<=cert[-1]):
                continue
            mon=[(-x.numerator)**k*x.denominator**(n-k)*(-1)**j for k in range(n+1)]
            def ev(f):
                return sum(y*z for y,z in zip(f,mon))
            if ev(base)>0 and all(ev(f)>=0 for f in fs):
                cert.append(x)
                break
        else:
            return None
    return tuple(cert)

t=sp.Symbol("t")
def sturm(f):
    P=sp.Poly.from_list(f[::-1],gens=t,domain=sp.ZZ)
    S=P.sqf_part()
    return int(P.degree()),int(S.degree()),int(S.count_roots(-sp.oo,0)),int(S.count_roots(-sp.oo,sp.oo))

def H(g,r):
    return tuple(sum(b*comb(r-1-2*j,k-j) for j,b in enumerate(g)
                     if 0<=k-j<=r-1-2*j) for k in range(r))

patterns=[(r-s-h,s,h) for r in range(9,18) for s in range(1,r)
          for h in range(s,r-s) if r-s-h>=1]
assert value(tensor(2,3,2,4),4,8)==(7518,2084141,34141342,76099108,13889709)
start=time.monotonic()
for q in (2,4,8,16,64,256):
    stats=Counter()
    fails=[]
    for a,s,h in patterns:
        T=tensor(q,a,s,h)
        U=shifted(T,s+1,h+1)
        base=U[0][0]
        assert base==value(T,s+1,h+1)
        sep=separators(base,[f for row in U for f in row])
        if sep is not None:
            stats["all sizes"]+=1
            if (q,a,s,h)==(2,3,2,4):
                print("all-size example",q,a,s,h,"Gamma at minimum",base,
                      "positive separator magnitudes",sep,flush=True)
        else:
            stats["unresolved orthants"]+=1
            fails.append((a,s,h))
            # Probe both growth orders, including transitions where PG
            # and the faster block compete at a finite field size.
            for c,e,u,v in [(1,1,1,0),(1,1,0,1),(3,2,2,1),(2,3,1,2),
                            (1,7,max(2,a//2),0),(7,1,0,max(2,a//2)),
                            (2,1,a+1,max(1,a-1)),(1,2,max(1,a-1),a+1)]:
                n,m=s+c*q**u,h+e*q**v
                g=value(T,n,m)
                if separators(g,[]) is None:
                    d,sd,neg,real=sturm(prim(g))
                    if sd!=real:
                        hp=H(g,a+s+h)
                        print("FINITE WITNESS (q,a,s,h,n,m)",(q,a,s,h,n,m),
                              "H* ascending",hp,
                              "(degree,sqf degree,negative,whole-line)",sturm(prim(hp)),flush=True)
                        raise SystemExit
                    if neg!=d:
                        print("finite degeneracy",q,a,s,h,n,m,d,sd,neg,real,flush=True)
                stats["individual finite tests"]+=1
        stats["patterns"]+=1
        if time.monotonic()-start>235:
            break
    print("q",q,"of",len(patterns),"unordered patterns",dict(stats),
          "first unresolved",fails[:5],"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
```
