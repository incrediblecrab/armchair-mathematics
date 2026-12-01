```python
from math import comb, factorial, gcd
from fractions import Fraction as F
from functools import cache, reduce
from collections import Counter
import sympy as sp
import numpy as np
import time

# Boundary sector: n=s+c*q^u, m=h+e fixed, u>0.
# Write B=h+a-1. Fold each h<m<=B exactly. For m>B, put y=m-B:
# B!*binom(B+y,z) is an integer polynomial in y, with y>0.
# Index growth sites by (gamma index j, n exponent p, q degree d).
# Terms c^p*y^b at a tied site are kept separate for sign certificates.
bits=512
Q=1<<bits
t=sp.Symbol("t")

@cache
def G(i,j):
    return 1 if j in (0,i) else G(i-1,j-1)+Q**j*G(i-1,j)
@cache
def J(d):
    return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))
def add(f,g,m):
    if m:
        for j,z in enumerate(g):
            f[j]+=m*z
def gap(f,g,d,top,m):
    assert d>0
    if not d%2:
        m=-m
    for i,b in enumerate(J(d-int(top))):
        for j,z in enumerate(g):
            f[i+j]+=m*b*z

@cache
def mix(i,b):
    if i+b==0:
        return (1,)
    rows=[[0]*(k//2+1) for k in range(i+b)]
    for j in range(i+1):
        for z in range(b+1-(j==i)):
            add(rows[j+z],mix(j,z),G(i,j)*comb(b,z))
    f=[0]*((i+b)//2+1)
    for k,row in enumerate(rows):
        gap(f,row,i+b-k,False,1)
    return tuple(f)

def tensor(a,s,h):
    r=a+s+h
    @cache
    def core(R,top,b,I):
        f=[0]*((R-int(top))//2+1)
        for i in range(I+1):
            gap(f,mix(i,b),R-i-b,top,G(a,i))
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
                    add(f,base(R,False,P,Z),comb(l,k))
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
            row.append(f)
        out.append(row)
    return out

@cache
def weights(B,m):
    if m is not None:
        return tuple((comb(m,z),) for z in range(B+1))
    row=[1]
    out=[]
    for z in range(B+1):
        out.append(tuple(k*(factorial(B)//factorial(z)) for k in row))
        row=[(B-z)*k+l for k,l in zip(row+[0],[0]+row)]
    return out

def head(x):
    v=abs(x)
    d=v.bit_length()//bits
    U=1<<(bits*d)
    b=(2*v+U)//(2*U)
    assert b and 2*abs(v-b*U)<U
    return d,b if x>0 else -b

def sites(T,m):
    A,B=len(T)-1,len(T[0])-1
    n=len(T[0][0])-1
    W=weights(B,m)
    out=[[] for j in range(n+1)]
    for p,row in enumerate(T):
        C=[[0]*(n+1) for b in range(1 if m is not None else B+1)]
        for z,f in enumerate(row):
            for b,w in enumerate(W[z]):
                add(C[b],f,w)
        for j in range(n+1):
            terms=[(head(f[j]),b) for b,f in enumerate(C) if f[j]]
            if not terms:
                continue
            d=max(k for (k,v),b in terms)
            poly=tuple((b,v*(factorial(A)//factorial(p)))
                       for (k,v),b in terms if k==d)
            out[j].append((j,p,d,poly))
    return [[v for v in row if not any(w[1]>v[1] and w[2]>=v[2] for w in row)]
            for row in out]

def primitive(f):
    g=reduce(gcd,f)
    return tuple(z//g for z in f)

def record(active):
    lo=min(v[0] for v in active)
    hi=max(v[0] for v in active)
    p0=min(v[1] for v in active)
    D={}
    for j,p,d,row in active:
        for b,w in row:
            D.setdefault((p-p0,b),[0]*(hi-lo+1))[j-lo]+=w
    g=reduce(gcd,(w for f in D.values() for w in f))
    return tuple(sorted((p,b,tuple(w//g for w in f)) for (p,b),f in D.items()))

def sweep(rows):
    flat=sum(rows,[])
    u=F(0)
    records={}
    while True:
        den,num=u.denominator,u.numerator
        def weight(v):
            return v[2]*den+v[1]*num
        edges=[]
        for generic in ([True] if u==0 else [False,True]):
            hull=[]
            for j,row in enumerate(rows):
                v=max(row,key=lambda v:(weight(v),v[1]))
                while len(hull)>1:
                    f,g=hull[-2:]
                    i,k=f[0],g[0]
                    A=(weight(g)-weight(f))*(j-k)-(weight(v)-weight(g))*(k-i)
                    B=(g[1]-f[1])*(j-k)-(v[1]-g[1])*(k-i)
                    if A>0 or (A==0 and generic and B>0):
                        break
                    hull.pop()
                hull.append(v)
            for f,g in zip(hull,hull[1:]):
                i,k=f[0],g[0]
                active=[]
                upper=None
                for v in flat:
                    j=v[0]
                    D=(k-j)*f[2]+(j-i)*g[2]-(k-i)*v[2]
                    P=(k-j)*f[1]+(j-i)*g[1]-(k-i)*v[1]
                    w=D*den+P*num
                    assert w>=0 and not (generic and w==0 and P<0)
                    if w==0 and (not generic or P==0):
                        active.append(v)
                    if generic and P<0:
                        x=F(D,-P)
                        upper=x if upper is None else min(upper,x)
                rec=record(active)
                if generic:
                    edges.append((upper,rec,f,g))
                else:
                    records.setdefault(rec,(u,F(weight(f)-weight(g),den*(k-i))))
        end=min((end for end,*_ in edges if end is not None),default=None)
        test=u+1 if end is None else (u+end)/2
        for _,rec,f,g in edges:
            lam=(f[2]-g[2]+test*(f[1]-g[1]))/(g[0]-f[0])
            records.setdefault(rec,(test,lam))
        if end is None:
            return records
        assert end>u
        u=end

@cache
def sturm(f):
    P=sp.Poly.from_list(f[::-1],gens=t,domain=sp.ZZ)
    S=P.sqf_part()
    neg=int(S.count_roots(-sp.oo,0))
    real=neg if min(f)>=0 and f[0]>0 else int(S.count_roots(-sp.oo,sp.oo))
    return int(P.degree()),int(S.degree()),neg,real

@cache
def separate(polys):
    n=len(polys[0])-1
    if len(polys)==1:
        return sturm(polys[0])==(n,n,n,n)
    for j in (0,n):
        if min(f[j] for f in polys)<0 or max(f[j] for f in polys)<=0:
            return False
    if n==1:
        return True
    knots={0.}
    for f in polys:
        ff=np.trim_zeros(np.array(f[::-1],dtype=float),'f')
        for z in np.roots(ff):
            if z.real<0 and abs(z.imag)<1e-6*max(1,-z.real):
                knots.add(-float(z.real))
    knots=sorted(knots)
    knots.append(2*knots[-1]+1)
    prev=F(0)
    count=0
    for l,r in zip(knots,knots[1:]):
        x=F((l+r)/2).limit_denominator(10**10)
        if x<=prev:
            continue
        mon=[(-x.numerator)**j*x.denominator**(n-j) for j in range(n+1)]
        vals=[(-1)**(count+1)*sum(y*z for y,z in zip(f,mon)) for f in polys]
        if min(vals)>=0 and max(vals)>0:
            count+=1
            prev=x
            if count==n-1:
                return True
    return False

# Unsigned chain factors at q=1 are bounded by labeling entry steps on
# <=r+2a elements and by the J-factor l1 bound 2^r. Each binomial cell
# is bounded by the unsigned total at n=s+a,m=h+a (both cover all cells).
# Folding multiplies by at most B!*2^(B+1); it cannot invalidate head().
rmax=17
assert (18**(3*rmax+1)*2**(2*rmax+1)*factorial(rmax)) < Q//4

stats=Counter()
rankcounts=Counter()
failed=Counter()
start=time.monotonic()
patterns=[(r-s-h,s,h) for b in range(2,17) for r in (17,9,16,10,15,11,14,12,13)
          for s in range(1,b) for h in [b-s] if r-b>=1]
for idx,(a,s,h) in enumerate(patterns,1):
    T=tensor(a,s,h)
    B=h+a-1
    for m in [None]+list(range(h+1,B+1)):
        tag="tail" if m is None else "fixed"
        rr=sweep(sites(T,m))
        stats[tag+" regimes"]+=1
        stats[tag+" face systems"]+=len(rr)
        for rec,(u,lam) in rr.items():
            polys=tuple(sorted({primitive(f) for p,b,f in rec}))
            if separate(polys):
                stats[tag+" certified"]+=1
                continue
            failed[tag]+=1
            if failed[tag]==1:
                print("first uncertified",tag,"(a,s,h,m,u,lambda)",(a,s,h,m,u,lam),
                      "basis c^p*(m-B)^b",rec,flush=True)
            for c,y in ((1,1),(3,2),(2,3),(100,1),(1,100),(10**5,1),(1,10**5)):
                f=primitive(tuple(sum(c**p*y**b*v[j] for p,b,v in rec)
                                  for j in range(len(polys[0]))))
                if not f[0] or not f[-1]:
                    stats["endpoint cancellations"]+=1
                    continue
                cert=sturm(f)
                if cert[1]!=cert[3]:
                    print("NONREAL LIMIT",a,s,h,"m",B+y if m is None else m,
                          "u,c,lambda",u,c,lam,"ascending",f,"certificate",cert,flush=True)
                    raise SystemExit
    rankcounts[a+s+h]+=1
    if idx==1 or idx%100==0:
        print("patterns",idx,"stats",dict(stats),"uncertified",dict(failed),
              "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
print("boundary sector complete for",idx,"of",len(patterns),"ordered patterns",
      sorted(rankcounts.items()),"face statistics",dict(stats),"uncertified",dict(failed),
      "unique sign systems",separate.cache_info(),flush=True)
```
