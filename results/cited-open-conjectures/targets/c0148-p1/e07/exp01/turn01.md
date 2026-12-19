```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="wilson_pieri_", dir=".")).resolve()
source = r'''
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic

@cache
def parts(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((i,)+p for i in range(cap,0,-1) for p in parts(n-i,i))

@cache
def cells(p):
    return tuple((i,j,p[i]-j-1,sum(x>j for x in p[i+1:]))
                 for i in range(len(p)) for j in range(p[i]))

@cache
def vertical(p,k):
    # All subpartitions obtained by removing a vertical k-strip.
    if not k:
        return (p,)
    if len(p)<k:
        return ()
    j=1
    while j<len(p) and p[j]==p[0]:
        j+=1
    return tuple(tuple(v for v in (p[0],)*(j-r)+(p[0]-1,)*r if v)+s
                 for r in range(min(k,j)+1) for s in vertical(p[j:],k-r))

def interlaces(big,small):
    return all((big[i] if i<len(big) else 0)>=x>=
               (big[i+1] if i+1<len(big) else 0)
               for i,x in enumerate(small)) and len(big)<=len(small)+1

def pieri(old,new):
    # Coefficient of J_new in J_old J_(r).
    # In a changed column use c'=1-q^(arm+1)t^leg;
    # outside those columns use c=1-q^arm t^(leg+1).
    r=sum(new)-sum(old)
    changed={j for i,x in enumerate(new)
             for j in range(old[i] if i<len(old) else 0,x)}
    f=Counter((k,0) for k in range(1,r+1))
    for p,sg in ((old,1),(new,-1)):
        for i,j,a,l in cells(p):
            f[(a+1,l) if j in changed else (a,l+1)]+=sg
    return Counter({k:v for k,v in f.items() if v})

def fake_unshifted(p):
    n=sum(p)
    hooks=[a+l+1 for i,j,a,l in cells(p)]
    h=comb(n,2)-sum(k-1 for k in hooks)
    v=[1]+[0]*h
    for k in range(1,n+1):
        for i in range(h,k-1,-1):
            v[i]-=v[i-k]
    for k in hooks:
        for i in range(k,h+1):
            v[i]+=v[i-k]
    return v

class Engine:
    def __init__(self,N):
        self.N=N
        self.T=2*N+1       # encode q=B^T, t=B
        self.w=8*(( (2**N*factorial(N)).bit_length()+2+7)//8)
        self.B=1<<self.w
        self.J={}
        self.D={}
    def row(self,n):
        out={}
        for p in parts(n):
            v=sum(x<<(self.w*self.T*i) for i,x in enumerate(fake_unshifted(p)) if x)
            for i,j,a,l in cells(p):
                v=(v<<(self.w*self.T*i))-(v<<(self.w*(self.T*j+1)))
            out[p]=v
        return out
    def product(self,old,r):
        # (3.12) times J_old: every e_k multiplication is the
        # vertical-strip Littlewood-Richardson rule.
        if r==0:
            return self.J[old]
        key=(old,r)
        if key in self.D:
            return self.D[key]
        out={}
        for k in range(1,r+1):
            prev=self.product(old,r-k)
            s=self.w*((r-k)*self.T+k)
            shifts=[self.w*self.T*j for j in range(r-k+1,r)]
            for p in parts(sum(old)+r):
                x=sum(prev.get(z,0) for z in vertical(p,k))
                if not x:
                    continue
                x-=x<<s
                for j in shifts:
                    x-=x<<j
                out[p]=out.get(p,0)+(x if k%2 else -x)
        self.D[key]={p:y for p,y in out.items() if y}
        return self.D[key]
    def solve(self,mu,earlier):
        old,r=mu[:-1],mu[-1]
        pivot=pieri(old,mu)
        terms=[(1,Counter(),self.product(old,r))]
        for nu in earlier:
            if interlaces(nu,old):
                terms.append((-1,pieri(old,nu),self.J[nu]))
        # Common denominator of the generic ratios after dividing by pivot.
        den=Counter()
        for sg,f,V in terms:
            f.subtract(pivot)
            for z,k in f.items():
                den[z]=max(den[z],-k)
        Q=sum(comb(x,2) for x in mu)
        R=sum((i+1)*x for i,x in enumerate(mu))
        bits=self.w*(self.T*Q+R+1)
        mod=1<<bits
        mask=mod-1
        out={}
        for sg,f,V in terms:
            f.update(den)
            shifts=sorted(self.w*(self.T*a+b)
                          for (a,b),e in f.items() for _ in range(e)
                          if self.w*(self.T*a+b)<bits)
            for p,x in V.items():
                x &= mask
                for s in shifts:
                    x=(x-(x<<s)) & mask
                out[p]=out.get(p,0)+sg*x
        # All binomials are units modulo 2^bits. Their inverses use
        # (1-z)^(-1)=(1+z)(1+z^2)... . No t=q^(-d) has been taken.
        shifts=[]
        for (a,b),e in den.items():
            s=self.w*(self.T*a+b)
            while s<bits:
                shifts.extend([s]*e)
                s*=2
        for p,x in out.items():
            x &= mask
            for s in shifts:
                x=(x+(x<<s)) & mask
            out[p]=x-mod if x>=mod//2 else x
        return {p:x for p,x in out.items() if x}
    def level(self,n):
        row=(n,)
        self.J[row]=self.row(n)
        order=sorted((p for p in parts(n) if 2<=len(p)<=3),key=lambda p:
                     (p[2] if len(p)==3 else 0,p[1]))
        earlier=[row]
        for p in order:
            self.J[p]=self.solve(p,earlier)
            earlier.append(p)
        return earlier
    def unpack(self,mu,x):
        if not x:
            return ()
        Q=sum(comb(i,2) for i in mu)
        R=sum((i+1)*v for i,v in enumerate(mu))
        L=self.T*Q+R+1
        w,B=self.w,self.B
        bias=((1<<(w*L))-1)//(B-1)*(B//2)
        raw=(x+bias).to_bytes(L*(w//8),'little')
        size=w//8
        out=[]
        for i in range(L):
            v=int.from_bytes(raw[i*size:(i+1)*size],'little')-B//2
            if v:
                a,b=divmod(i,self.T)
                assert b<=R
                out.append((a,b,v))
        return tuple(out)

def normalized(poly,n,d):
    if not poly:
        return 0,[]
    terms=[(a-d*b,v) for a,b,v in poly]
    low=min(j for j,v in terms)
    high=max(j for j,v in terms)
    v=[0]*(high-low+1)
    for j,c in terms:
        v[j-low]+=c
    if not any(v):
        return 0,[]
    # Divide by (q-1)^n, checking every division for zero remainder.
    for _ in range(n):
        v=list(accumulate(v))
        assert v.pop()==0
    if n%2:
        v=[-x for x in v]
    i=next(i for i,x in enumerate(v) if x)
    while not v[-1]:
        v.pop()
    return low+i,v[i:]

def eligible(mu,lam,d):
    return (sum(mu)-len(lam)>=5 and
            len(lam)>=max(i+(r+d-1)//d for i,r in enumerate(mu)))

def scan(E,n,order):
    counts=Counter()
    for mu in order:
        if len(mu)!=3:
            continue
        for lam in parts(n):
            if not eligible(mu,lam,2*n):
                continue
            poly=E.unpack(mu,E.J[mu].get(lam,0))
            for d in range(1,2*n+1):
                if not eligible(mu,lam,d):
                    continue
                lo,v=normalized(poly,n,d)
                counts[(mu[2],'nonzero' if v else 'zero')]+=1
                counts[(mu[2],'positive powers')]+=sum(x>0 for x in v)
                for i,x in enumerate(v):
                    if x<0:
                        print('NEGATIVE',mu,lam,d,i+lo,x,'GENERIC',poly,flush=True)
                        raise RuntimeError('negative normalized coefficient')
    return sorted(counts.items())
'''
(work/"pieri_w.py").write_text(source)
sys.path.insert(0,str(work))
from pieri_w import *
print("WORK",work,flush=True)
start=monotonic()
E=Engine(12)
diag_checks=0
for n in range(1,13):
    order=E.level(n)
    if n<=10:
        # q=t=2: P_mu=s_mu, so all off-diagonals must vanish.
        for mu in order:
            diag=1
            for i,j,a,l in cells(mu):
                diag*=1-2**(a+l+1)
            for lam in parts(n):
                poly=E.unpack(mu,E.J[mu].get(lam,0))
                assert sum(v<<(a+b) for a,b,v in poly)==(diag if mu==lam else 0),(mu,lam)
                diag_checks+=1
    if n==12:
        print("n=12 scan by third part:",scan(E,n,order),flush=True)
print("diagonal-specialization comparisons",diag_checks,"seconds",round(monotonic()-start,2))
```
