```python
from math import comb, gcd, isqrt
from functools import cache
from fractions import Fraction
from itertools import combinations
import numpy as np

RMAX = 18
B = 1 << 256
br = [(B**d-1)//(B-1) for d in range(RMAX+3)]
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Exact polynomial arithmetic by evaluation at B. Only decode final H*,
# whose nonnegative coefficients are <= (2n)^(r-1) by Theorem 4.9.
def D(d): return (-1)**(d+1)*br[d+1]
def L(d): return (-1)**(d+1)*br[d]
fb = [1]
for k in range(1,RMAX+1):
    fb.append(sum(C(k,i)*D(k-i)*fb[i] for i in range(k)))

# A two-color prefix DP: below the top the closed prefixes are (i,j)
# with i<a, or (h,j), of ranks i+j and a+j, respectively. This is the
# closure test from rank(i,j)=min(r,i+j,a+j). Downward transitions use
# binomial numbers of subprefixes. D computes F* and L computes H*
# from F* (Propositions 4.6-4.7).
@cache
def sat(a,j,i):
    # coefficient of binom(h,i) in F* below the saturated prefix (h,j)
    return (sum(C(j,t)*D(a+j-i-t)*fb[i+t] for t in range(j+1))
            + sum(C(j,t)*D(j-t)*sat(a,t,i) for t in range(j)))
@cache
def row(r,a,j):
    return tuple(L(r-a-j)*sat(a,j,i) if i<a else -L(r-i-j)*fb[i+j]
                 for i in range(r-j))
@cache
def uniformH(r,n):
    return sum(C(n,i)*L(r-i)*fb[i] for i in range(r))
def gamma(r,n,H):
    assert (2*n)**(r-1)<B and H>=0
    coeff=[]
    for i in range(r):
        H,c=divmod(H,B)
        coeff.append(c)
    assert H==0 and coeff==coeff[::-1]
    g=[]
    for j in range((r-1)//2+1):
        g.append(coeff[j]-sum(v*C(r-1-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
@cache
def U(r,n):
    g=gamma(r,n,uniformH(r,n))
    assert g[0]==C(n-1,r-1)
    return g
@cache
def delta(r,n,a,h):
    assert 1<=a<min(h,r) and n-h>=r-a
    ch=[C(h,i) for i in range(r)]
    diff=sum(C(n-h,j)*sum(v*w for v,w in zip(row(r,a,j),ch))
             for j in range(r-a))
    g=gamma(r,n,uniformH(r,n)+diff)
    return tuple(x-y for x,y in zip(g,U(r,n)))

def primitive(p):
    while p and not p[-1]: p.pop()
    if not p: return []
    d=gcd(*p)
    return [v//d for v in p]
def rem(p,q):
    p=list(p)
    b=abs(q[-1])
    s=1 if q[-1]>0 else -1
    while len(p)>=len(q):
        a=p[-1]*s
        t=len(p)-len(q)
        p=[b*v for v in p]
        for j,v in enumerate(q): p[j+t]-=a*v
        p=primitive(p)
    return p
def var(seq):
    s=[v>0 for v in seq if v]
    return sum(x!=y for x,y in zip(s,s[1:]))
def sturm(g):
    import sympy as sp
    p=primitive(list(g))
    seq=[p,primitive([i*p[i] for i in range(1,len(p))])]
    while seq[-1]:
        t=rem(seq[-2],seq[-1])
        if not t: break
        seq.append([-v for v in t])
    if len(seq[-1])>1:
        x=sp.Symbol("z")
        f=sp.Poly.from_list(p[::-1],x).sqf_part()
        return sturm(tuple(map(int,f.all_coeffs()[::-1])))
    vm=var([p[-1]*(-1)**(len(p)-1) for p in seq])
    v0=var([p[0] for p in seq])
    return len(seq[0])-1,vm,v0
def checked(r,n,counts):
    g=list(U(r,n))
    for a,h,k in counts:
        for i,v in enumerate(delta(r,n,a,h)): g[i]+=k*v
    d,l,u=sturm(g)
    if g[0]<=0 or l-u!=d:
        print("DEFICIT",r,n,counts,g,(d,l,u),flush=True)
        raise ArithmeticError
    return tuple(g),(d,l,u)

def homog(g,x):
    p,q=x.numerator,x.denominator
    v=0
    for i,w in enumerate(g): v+=w*p**i*q**(len(g)-1-i)
    return v
def separators(gs):
    deg=len(gs[0])-1
    lo=[float("inf")]*deg
    hi=[0]*deg
    for k,g in enumerate(gs):
        if g[0]<=0 or g[-1]<=0: return None,("endpoint",k)
        roots=np.roots(np.array(g[::-1],dtype=float)/max(map(abs,g)))
        if any(abs(x.imag)>1.e-7*max(1.e-8,abs(x.real)) or x.real>=0 for x in roots):
            return None,("root proposal",k,sturm(g))
        vals=sorted(-x.real for x in roots)
        lo=list(map(min,lo,vals))
        hi=list(map(max,hi,vals))
    xs=[]
    for i in range(deg-1):
        if hi[i]>=lo[i+1]: return None,("gap",i)
        x=-Fraction(float((hi[i]*lo[i+1])**0.5)).limit_denominator(10**8)
        # Prefer a small rational strictly inside the same gap.
        for den in (1,2,4,8,16,32,64,128,256,512,1024,4096,16384,65536):
            num=int(den*hi[i])+1
            if num/den<lo[i+1]:
                x=Fraction(-num,den)
                break
        if not all((-1)**(i+1)*homog(g,x)>0 for g in gs):
            return None,("exact sign",i)
        xs.append(x)
    return tuple(xs),None

assert gamma(3,4,uniformH(3,4))==(3,5)
assert sturm((2,3,1))==(2,2,0)
assert sturm((1,2,1))==(1,1,0)
for r in range(7,19):
    seen=set()
    ncore=ndesign=0
    for n in (2*r+4,3*r+1,5*r+3):
        for a,b in combinations(range(1,r),2):
            if a+b<r: continue
            for c in sorted({0,a+b-r,max(0,2*a-r)}):
                for h,k in ((a+1,b+1),(a+2,b+3),(a+1,b+5)):
                    if c>min(h,k) or c>a+b-r: continue
                    for i in {1,max(1,(n-k)//(h-c))}:
                        if i>1 and c>2*a-r: continue
                        jmax=(n-c-i*(h-c))//(k-c)
                        if jmax<1: continue
                        for j in {1,jmax}:
                            if j>1 and c>2*b-r: continue
                            counts=((a,h,i),(b,k,j))
                            if (n,counts) in seen: continue
                            seen.add((n,counts))
                            checked(r,n,counts)
                            ncore+=1
    # Lines y=mx+t and vertical lines over F_q. The first slopes use a
    # full line, remaining slopes use its first q-1 points in lex order.
    q=next(p for p in (11,13,17,19,23) if p>=r+1)
    n=q*q
    for a,b in combinations(range((r+2)//2,r),2):
        for m in {1,(q+1)//2,q}:
            counts=((a,q,m*q),(b,q-1,(q+1-m)*q))
            g,sv=checked(r,n,counts)
            ndesign+=1
            if r==9 and m==1 and (a,b)==(5,8):
                print("design checkpoint",r,q,counts,g,sv)
    print("explicit",r,ncore,ndesign,flush=True)

    # Disjoint (r-1)-prefix packing bound: at most one cap can contain
    # >=a of such a prefix. Test the vertices of the resulting simplex.
    ok=[]; bad=[]; nv=0
    for n in sorted(set(range(r+1,r+9))|{2*r,3*r,5*r}):
        base=U(r,n)
        gs=[base]; ts=[None]
        for a in range(1,r):
            for h in range(a+1,n-r+a+1):
                t=sum(C(h,i)*C(n-h,r-1-i) for i in range(a,r))
                correction=delta(r,n,a,h)
                gs.append(tuple(t*v+C(n,r-1)*w for v,w in zip(base,correction)))
                ts.append((a,h))
        nv+=len(gs)-1
        sep,err=separators(gs)
        if sep is None:
            bad.append((n,err,ts[err[1]] if err[0] in ("endpoint","root proposal") else None))
        else:
            ok.append(n)
            if r==9 and n==2*r:
                print("simplex checkpoint",r,n,sep,
                      [min((-1)**(j+1)*homog(g,x) for g in gs) for j,x in enumerate(sep)])
    print("simplex",r,"vertices",nv,"certified n",ok,"other",bad,flush=True)
```
