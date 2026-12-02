```python
from pathlib import Path
import shutil, subprocess, sys, time

W = Path("nicol35_gyh5nnl_").resolve()
print("previous backend available:", (W/"factor").is_file(), flush=True)
print("other arithmetic backends:", {s:shutil.which(s) for s in ("Singular","M2","gap","gp","sagemath","magma","julia","Mathematica")}, flush=True)
if not (W/"factor").is_file():
    raise SystemExit

src = r'''
from helpers import S, phi, factors, resultant, modrem
from math import gcd, prod
from functools import lru_cache
import numpy as np
import sympy as sp
import time, subprocess

def tracepoly(a,l):
    # a(x) = x^h H(x+1/x).  Build H by the Dickson recurrence.
    h=(len(a)-1)//2
    assert len(a)==2*h+1 and a==a[::-1]
    prev=np.array([2],dtype=np.int32)
    cur=np.array([0,1],dtype=np.int32)
    ans=np.zeros(h+1,dtype=np.int32); ans[0]=a[h]%l
    for k in range(1,h+1):
        if a[h+k]%l:
            ans[:k+1]=(ans[:k+1]+(a[h+k]%l)*cur)%l
        if k<h:
            nex=np.zeros(k+2,dtype=np.int32);nex[1:]=cur
            nex[:k]=(nex[:k]-prev)%l
            prev,cur=cur,nex
    return ans.tolist()

@lru_cache(None)
def realphi(d,l):
    return tracepoly(phi(d),l)

def value(g,t,l):
    v=0
    for c in reversed(g): v=(t*v+c)%l
    return v

def signature(g,l,ds):
    k=len(g)-1
    row=[k,value(g,2,l),(-1 if k%2 else 1)*value(g,-2,l)%l]
    for d in ds:
        h=realphi(d,l)
        r=modrem(g,h,l)
        u=resultant(h,r,l) if r else 0
        row.append(u*u%l)
    return tuple(row)

def tracesieve(R,p,l,ds,timeout,verbose=True):
    start=time.monotonic()
    H=tracepoly(R,l)
    assert H[-1]==2 and H[0]%l==H[0]
    fs=factors(H,l,timeout)
    if fs is None:
        print("ramified trace",p,l,flush=True)
        return None
    rows=[signature(g,l,ds) for g in fs]
    if verbose:
        print("p,ell",p,l,"trace rows (degree,U(1),U(-1),norms):",rows,flush=True)
    # A reciprocal split not induced by a proper trace factor would be
    # R=U U*, since R is primitive, so both R(1) and R(-1) would be squares
    # in absolute value. A self-reciprocal simple modular factor also rules
    # out such a split: it would appear twice in U U*.
    a,b=sum(R),sum(R[::2])-sum(R[1::2])
    assert a in (1,2) and b in (1,2) and gcd(*R)==1
    selfrec=[k for k,u,v,*_ in rows
             if pow(((-1 if k%2 else 1)*u*v)%l,(l-1)//2,l)==l-1]
    pair_impossible=(a==2 or b==2 or bool(selfrec))
    ok=[{1,a},{1,b}]+[{1,pow(2,int(sp.totient(d)),l)} for d in ds]
    counts=[0]*(len(ok)+1); surv=set()
    if len(fs)>22:
        print("too many subsets",len(fs),flush=True);return None
    def visit(i,k,r):
        if i<len(rows):
            visit(i+1,k,r)
            f=rows[i]
            visit(i+1,k+f[0],tuple(a*b%l for a,b in zip(r,f[1:])))
        elif 0<k<len(H)-1:
            counts[0]+=1
            for j,(a,b) in enumerate(zip(r,ok)):
                if a not in b:break
                counts[j+1]+=1
            else:surv.add(k)
    visit(0,0,(1,)*len(ok))
    print("trace sieve",p,l,"d",ds,"counts",counts,"surviving trace degrees",sorted(surv),
          "R(+1,-1)",(a,b),"self-reciprocal trace degrees",selfrec,
          "seconds",round(time.monotonic()-start,2),flush=True)
    return surv,pair_impossible

def divide(f,g):
    if len(f)<len(g):return None
    r=f[:];q=[0]*(len(f)-len(g)+1)
    terms=[(i,c) for i,c in enumerate(g) if c]
    for j in reversed(range(len(q))):
        q[j]=a=r[j+len(g)-1]
        if a:
            for i,c in terms:r[i+j]-=a*c
    return None if any(r) else q

def stripped(p):
    f=S(p);N=len(f)-1;center=24*(p+1);limit=7*N
    assert 2*N*N<prod((2,3,5,7,11,13,17,19,23,29))
    A,B=phi(35),phi(39)
    AA,BB,AB=(np.convolve(u,v).tolist() for u,v in ((A,A),(B,B),(A,B)))
    h=[0]*(center+1)
    for u,v,scale in ((AA,BB,1),(BB,AA,1),(AB,AB,2)):
        for i,a in enumerate(u):
            for j,b in enumerate(v):h[abs(p*i+j-center)]+=scale*a*b
    tr=[0]+[k*(h[0]+sum(h[k::k])) for k in range(1,limit+1)]
    for r in sp.primerange(2,limit+1):
        for j in range(limit//r,0,-1):tr[r*j]-=tr[j]
    assert min(tr)>=0
    removed=[]
    for d in range(1,limit+1):
        if tr[d]==0:
            g=phi(d)
            while (new:=divide(f,g)) is not None:
                f=new;removed.append(d)
    return f,removed

def dsminus(p):
    ds=[]
    for d in map(int,sp.divisors(p-1)):
        m=d//2 if d%2==0 else d
        if d not in (35,39) and m>1 and m%2 and sp.n_order(2,m)==sp.totient(m):
            ds.append(d)
    return ds
'''
(W/"trace35.py").write_text(src)
sys.path.insert(0,str(W))
from trace35 import stripped, dsminus, tracesieve
from sympy import primerange

deadline=time.monotonic()+282
for p in [251]+[p for p in primerange(17,100) if p!=23]:
    R,removed=stripped(p); ds=dsminus(p)
    print("strip",p,removed,"degree",len(R)-1,flush=True)
    common=None
    pair_impossible=False
    for l in (17,47,101,7):
        left=deadline-time.monotonic()
        if left<5:break
        try:
            ans=tracesieve(R,p,l,ds,min(left-1,85),verbose=p==251)
        except subprocess.TimeoutExpired:
            print("timeout",p,l,flush=True);continue
        if ans is not None:
            degrees,flag=ans
            common=degrees if common is None else common & degrees
            pair_impossible |= flag
            if not common and pair_impossible:
                print("CERTIFIED",p,flush=True);break
    if time.monotonic()+5>=deadline:break
```
