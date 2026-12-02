```python
from math import comb, gcd, isfinite
from functools import cache, reduce, lru_cache
from fractions import Fraction
from collections import Counter
import sympy as sp
import numpy as np
import time

# Certify entire finite-parameter regions, not just rays:
# expand Gamma in binom(n-s-1,p) binom(m-h-1,z) (q-2)^d.
# Every scalar basis weight is nonnegative, and weight (0,0,0) is one.
# Evaluate at q=2+2^bits and extract ALL signed digits, not just heads.
bits=640
B=1<<bits
bigq=B+2
# At q=1 the unsigned chain sum is bounded by (r+1)^(3r+1)
# by encoding entry steps on a+s+a+h+a elements. Raw binomial-cell
# sums are dominated by that specialization at n=s+a,m=h+a.
# J factors cost <=2^r; shifting n,m costs <=2^(s+h+2).
# Shifting q by 2 costs <=3^binom(a,2) since every flag of left
# subspaces is refined by a complete flag, of degree binom(a,2).
assert 18**52 * 2**36 * 3**comb(15,2) < B//4

@cache
def G(q,i,j):
    if j in (0,i):
        return 1
    return G(q,i-1,j-1)+q**j*G(q,i-1,j)

@cache
def J(d):
    return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))

def ax(f,g,w):
    if w:
        for j,c in enumerate(g):
            f[j]+=w*c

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
        for z in range(b+1-(j==i)):
            ax(rows[j+z],mixed(q,j,z),G(q,i,j)*comb(b,z))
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

def value(T,n,m):
    out=[0]*len(T[0][0])
    for p,row in enumerate(T):
        for z,f in enumerate(row):
            ax(out,f,comb(n,p)*comb(m,z))
    return tuple(out)

def digits(cell,a):
    rows=[]
    mask=B-1
    for k,x in enumerate(cell):
        d=0
        while x:
            y=x&mask
            if y>=B//2:
                y-=B
            assert abs(y)<B//4 and d<=comb(a,2)
            if d==len(rows):
                rows.append([0]*len(cell))
            rows[d][k]=y
            x=(x-y)>>bits
            d+=1
    return tuple(tuple(f) for f in rows)

def prim(f):
    g=reduce(gcd,f)
    return tuple(z//g for z in f)

@lru_cache(maxsize=40000)
def proposals(f):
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

def separators(base,polys):
    n=len(base)-1
    if min(base[0],base[-1])<=0:
        return None
    rr=proposals(base)
    if not rr:
        return None
    lo=list(rr[:-1])
    hi=list(rr[1:])
    for f in polys:
        if f[0]<0 or f[-1]<0:
            return None
        rr=proposals(f)
        if not rr:
            return None
        for j in range(n-1):
            lo[j]=max(lo[j],rr[j])
            hi[j]=min(hi[j],rr[j+1])
            if lo[j]>=hi[j]:
                return None
    cert=[]
    for j,(l,u) in enumerate(zip(lo,hi),1):
        if not isfinite(u):
            return None
        for den in (8,64,1024,10**6,10**12):
            x=Fraction((l+u)/2).limit_denominator(den)
            if x<=0 or (cert and x<=cert[-1]):
                continue
            mon=[(-x.numerator)**k*x.denominator**(n-k)*(-1)**j for k in range(n+1)]
            def ev(f):
                return sum(y*z for y,z in zip(f,mon))
            if ev(base)>0 and all(ev(f)>=0 for f in polys):
                cert.append(x)
                break
        else:
            return None
    return tuple(cert)

patterns=[(r-s-h,s,h) for r in range(9,18) for s in range(1,r)
          for h in range(s,r-s) if r-s-h>=1]
start=time.monotonic()
good=Counter()
bad=Counter()
best=None
example=None
nrows=0
for idx,(a,s,h) in enumerate(patterns,1):
    T=tensor(bigq,a,s,h)
    U=list(zip(*shift(list(zip(*shift(T,s+1))),h+1)))
    cells=[[digits(f,a) for f in row] for row in U]
    raw=cells[0][0][0]
    base=prim(raw)
    fs={prim(f) for row in cells for cell in row for f in cell if any(f)}
    sep=separators(base,fs)
    if idx==1 or (a,s,h)==(3,2,4) or (a,s,h)==(15,1,1):
        # Independent evaluations at a second field and nonminimum sizes
        # check the full packed polynomial including lower digits.
        n,m=s+5,h+9
        g=[0]*len(raw)
        for p,row in enumerate(cells):
            for z,cell in enumerate(row):
                w=comb(n-s-1,p)*comb(m-h-1,z)
                for d,f in enumerate(cell):
                    ax(g,f,w*6**d)
        assert tuple(g)==value(tensor(8,a,s,h),n,m)
    if sep is None:
        bad[a+s+h]+=1
    else:
        good[a+s+h]+=1
        nrows+=len(fs)
        if best is None or (a,a+s+h)>(best[0],sum(best[:3])):
            best=(a,s,h,sep,len(fs))
        if (a,s,h)==(3,2,4):
            example=(a,s,h,raw,sep,len(fs))
    if idx==len(patterns) or sum(patterns[idx])!=a+s+h:
        print("rank",a+s+h,"universal all-q/all-size",good[a+s+h],
              "unresolved",bad[a+s+h],"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
print("tested",idx,"of",len(patterns),"certified",sum(good.values()),
      "unresolved",sum(bad.values()),"distinct rows within certified patterns summed",nrows,
      "largest certified a",best,"rank-nine example",example,flush=True)
```
