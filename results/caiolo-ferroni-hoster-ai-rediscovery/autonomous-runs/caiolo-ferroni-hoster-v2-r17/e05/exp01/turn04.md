```python
from functools import cache
from itertools import product
from math import comb, gcd
from fractions import Fraction as F
import numpy as np
import sympy as sp

@cache
def gb(n,k,q):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@cache
def H(n,q):
    if not n: return (1,)
    # Theorem 4.1 grouped by penultimate flat; multiply by x+...+x^(n-j-1).
    h=[q**comb(n,2)]+[0]*(n-1)
    for j in range(n-1):
        a=gb(n,j,q)*q**comb(n-j,2)
        for k,b in enumerate(H(j,q)):
            for u in range(1,n-j): h[k+u]+=a*b
    assert h==h[::-1]
    return tuple(h)

@cache
def G(n,q):
    g=[]
    for i in range((n-1)//2+1):
        g.append(H(n,q)[i]-sum(a*comb(n-1-2*j,i-j) for j,a in enumerate(g)))
    return g

def types(q):
    N=q*(q+1)
    s={f"span{j}":(q*(q-k),N*(k==0),N*(k<=1),0,0)
       for j,k in (("0",0),("1",1),("2",2),("q",q))}
    s.update(empty=(q*q,N,N,-1,2),singleton=(q*q-1,q*q-1,N,0,1))
    for j,p in (("2",2),("q",q)):
        s["col"+j]=(q*q-p,q-1+q*(q-p),N-1,0,1-p)
    return s

def corrected(r,q,mix):
    a=G(r,q)[:]; D=(q-1)**(r-3)
    assert sum(n for s,n in mix)==D
    m,e,b,c,d=(sum(n*s[j] for s,n in mix) for j in range(5))
    def add(k,a0,a1=0):
        for i,v in enumerate(G(k,q)):
            a[i]+=v*a0
            if a1: a[i+1]+=v*a1
    add(r-1,-q-1-m)
    add(r-2,1+e,-1-b)
    add(r-3,c,d)
    return tuple(a)

def eval_hom(a,x): # integer numerator at rational x
    n,d=x.numerator,x.denominator
    h=a[-1]; e=1
    for b in a[-2::-1]:
        e*=d
        h=h*n+b*e
    return h

def certify_hull(r,q,vertices):
    # Floating roots only suggest separators; nothing passes without the
    # alternating integer signs for EVERY outer vertex.
    d=(r-1)//2; roots=[]
    for h in vertices:
        if min(h)<=0: return None
        a=[u*q**i for i,u in enumerate(h)]; m=max(a)
        rr=np.roots([float(v/m) for v in reversed(a)])
        if any(abs(z.imag)>1e-7*max(1,abs(z.real)) or z.real>=0 for z in rr):
            return None
        roots.append(sorted(-z.real for z in rr))
    out=[]
    for i in range(d-1):
        lo=max(z[i] for z in roots); hi=min(z[i+1] for z in roots)
        if not lo<hi: return None
        mid=F.from_float(float((lo+hi)/2))
        for den in (16,256,2**16,2**32,2**64,None):
            s=mid if den is None else mid.limit_denominator(den)
            if s>0 and (not out or s>out[-1]) and all(
                    (-1)**(i+1)*eval_hom(h,-q*s)>0 for h in vertices):
                out.append(s); break
        else: return None
    return tuple(out)

x=sp.Symbol("t")
def sturmcount(a):
    f=sp.Poly.from_list(list(reversed(a)),x,domain=sp.ZZ).primitive()[1]
    # Signed primitive pseudoremainders. Make scaling positive even for
    # negative leading coefficients.
    seq=[f,f.diff()]
    while seq[-1].degree()>0:
        u,v=seq[-2:]
        w=u.prem(v)
        if w.is_zero: break
        if v.LC()>0 or (u.degree()-v.degree()+1)%2==0: w=-w
        seq.append(w.primitive()[1])
    def changes(signs):
        v=[s for s in signs if s]
        return sum(a!=b for a,b in zip(v,v[1:]))
    left=changes([int(sp.sign(p.LC()))*(-1)**p.degree() for p in seq])
    right=changes([int(sp.sign(p.TC())) for p in seq])
    if seq[-1].degree():
        rep=seq[-1]
        f1=f.exquo(rep)
        return sturmcount(tuple(map(int,f1.all_coeffs()[::-1])))+sturmcount(
            tuple(map(int,rep.all_coeffs()[::-1])))
    return left-right

qs=(2,3,4,5,7,8,9,11,13,16,17,25,29,49,53,97,257,1009)
fail=[]; tested=0; ns=0; hulls=0
for r in range(5,37):
    for q in qs:
        D=(q-1)**(r-3)
        s=types(q)
        vv=[corrected(r,q,[(u,D)]) for u in s.values()]
        sep=certify_hull(r,q,vv)
        tested+=1
        if sep is None: fail.append((r,q))
        else:
            hulls+=1
            if r in (7,8,11,15,21) and q in (2,3,97):
                print("separators s=-t/q",r,q,tuple(map(str,sep)))
        if 7<=r<=14:
            # Pure and mixed actual patterns, including the two nonzero
            # plane signs. Repeated roots are counted with multiplicity.
            masks=("empty","singleton","col2","colq","spanq")
            selected=[[(s[k],D)] for k in masks]
            for i,k in enumerate(masks[:-1]):
                j=D*(i+1)//5
                selected.append([(s[k],D-j),(s["spanq"],j)])
            k=D//4
            selected.append([(s[n],k) for n in masks[:4]]+[(s["spanq"],D-4*k)])
            for h in set(corrected(r,q,z) for z in selected):
                a=sturmcount(h)
                if a!=len(h)-1:
                    print("STURM FAILURE",r,q,h,a,flush=True)
                    raise ArithmeticError
                ns+=1
    if r in (8,14,24,36):
        print("through rank",r,"hulls",hulls,"/",tested,
              "realizable Sturm checks",ns,"unresolved",fail[-12:],flush=True)
print("uncertified pairs",fail)
```
