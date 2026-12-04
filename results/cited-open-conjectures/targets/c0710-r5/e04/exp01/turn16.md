```python
from fractions import Fraction as F
from functools import reduce, lru_cache
from operator import xor
from itertools import combinations
from math import gcd, prod, isqrt, comb
from collections import Counter
import numpy as np
from sympy import factorint, primerange

# Resolve the two low-rank positive controls of turn 15 individually.
# In particular, P=(0,1) can be twice another rational Jacobian point.
# Do not assume P and rational 2-torsion generate modulo 2. Keep the
# full split-descent class independent of the odd-order sieve coordinate.
targets=((0,1,3,15,21,28),(0,1,4,9,16,25))
@lru_cache(None)
def fac(a):
    assert a
    return {int(p):int(v) for p,v in factorint(abs(a)).items()}
@lru_cache(None)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    v=0
    while not z%p: z//=p; v^=1
    if p==2: return v|(((z-1)//2%2)<<1)|(((z*z-1)//8%2)<<2)
    return v|(int(pow(z%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1
def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]
def pack(v): return sum(a<<(3*i) for i,a in enumerate(v))

def loc(E,p):
    I={0}
    for i,e in enumerate(E):
        v=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
        v[i]=reduce(xor,v); I.add(pack(v))
    def accept(v):
        if not reduce(xor,v): I.add(pack(v))
    if not p:
        for i in range(len(E)+1): accept([int(j>=i) for j in range(len(E))])
        return I
    s=8 if p==2 else p
    st=[(0,1)]
    while st:
        r,m=st.pop()
        U=[e for e in E if m//gcd(r-e,m)<s]
        if not U: accept([sc(r-e,p) for e in E])
        elif len(U)==1 and (r-U[0])%m==0: continue
        else: st.extend((r+j*m,m*p) for j in range(p))
    if p==2:
        for v in (1,2):
            for u in (1,3,5,7): accept([sc(u-2**v*e,2)^sc(2**v,2) for e in E])
    return I

def descent(H):
    fs=list(map(fac,H[1:]))
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    E=tuple(-c//h for h in H[1:])
    G=(-1,*sorted({2}.union(*(fac(e-f) for e,f in combinations(E,2)))))
    m=len(G); rows={}; imgs={}; trace=[]
    for p in (0,*G[1:]):
        I=loc(E,p); imgs[p]=I; B={}
        for t in I: ins(B,t)
        A=[sc(g,p) for g in G]
        tab=[sum(hil(a,v,p)<<i for i,a in enumerate(A)) for v in range(8)]
        for t in B.values():
            ins(rows,sum(tab[((t>>(3*j))&7)^(t>>12)]<<(j*m) for j in range(4)))
        trace.append((p,len(I),len(B),len(rows)))
    V=[0]
    for i in range(4*m):
        if i not in rows:
            x=1<<i
            for k in sorted(rows): x|=((rows[k]&x).bit_count()%2)<<k
            assert not any((r&x).bit_count()%2 for r in rows.values())
            V += [x^v for v in V]
    ub=4*m-len(rows)-4
    assert ub==1 and len(V)==32
    D=[]
    for v in V:
        bits=[(v>>(j*m))%(1<<m) for j in range(4)]
        ds=tuple(prod(g for i,g in enumerate(G) if b>>i&1) for b in bits+[reduce(xor,bits)])
        if all(pack([sc(d,p) for d in ds]) in I for p,I in imgs.items()): D.append(ds)
    return c,E,G,trace,D

def trim(a):
    while a and not a[-1]: a.pop()
    return tuple(a)
class Jac:
    O=((1,),())
    def __init__(self,H,p):
        self.p=p; self.H=H; self.f=(1,); self.P=((0,1),(1,))
        for h in H[1:]: self.f=self.mul(self.f,(1,h%p))
        self.pts=[(None,self.O)]
        self.ch=[0]+[1 if pow(x,(p-1)//2,p)==1 else -1 for x in range(1,p)]
        roots={r*r%p:r for r in range(p)}
        for x in range(p):
            z=prod(1+h*x for h in H[1:])%p
            if z not in roots: continue
            y=roots[z]
            for t in sorted({y,-y%p}): self.pts.append((x,((-x%p,1),(t,) if t else ())))
        n1=len(self.pts); nu=self.ch.index(-1)
        n2=p*p+1+sum(self.ch[prod((1+h*x)**2-nu*(h*y)**2 for h in H[1:])%p]
                      for x in range(p) for y in range(p))
        self.N=(n1*n1+n2)//2-p
        assert (n1*n1+n2)%2==0 and self.N%16==0
        self.ex=self.N//8
        self.ord=self.ex
        assert self.times(self.ord,self.P)==self.O
        for ell in fac(self.ex):
            while self.ord%ell==0 and self.times(self.ord//ell,self.P)==self.O: self.ord//=ell
    def addp(self,a,b,s=1):
        return trim([((a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0))%self.p
                     for i in range(max(len(a),len(b)))])
    def mul(self,a,b):
        if not a or not b: return ()
        t=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): t[i+j]+=x*y
        return trim([x%self.p for x in t])
    def div(self,a,b):
        assert b
        a=list(a); s=pow(b[-1],-1,self.p); q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            k=len(a)-len(b); v=a[-1]*s%self.p; q[k]=v
            for j,u in enumerate(b): a[j+k]=(a[j+k]-v*u)%self.p
            while a and not a[-1]: a.pop()
        return tuple(q),tuple(a)
    def exact(self,a,b):
        q,r=self.div(a,b); assert not r; return q
    def eg(self,a,b):
        s,t=(1,),(); u,v=(),(1,)
        while b:
            q,r=self.div(a,b); a,b=b,r
            s,t=t,self.addp(s,self.mul(q,t),-1)
            u,v=v,self.addp(u,self.mul(q,v),-1)
        k=(pow(a[-1],-1,self.p),)
        return tuple(self.mul(z,k) for z in (a,s,u))
    def add(self,D,E):
        if D==self.O: return E
        if E==self.O: return D
        a,b=D; c,d=E
        h,s,t=self.eg(a,c); w=()
        if h!=(1,):
            h,k,w=self.eg(h,self.addp(b,d))
            s=self.mul(s,k); t=self.mul(t,k)
        u=self.exact(self.mul(a,c),self.mul(h,h))
        if u==(1,): return self.O
        v=self.addp(self.mul(self.mul(s,a),d),self.mul(self.mul(t,c),b))
        if w: v=self.addp(v,self.mul(w,self.addp(self.mul(b,d),self.f)))
        v=self.div(self.exact(v,h),u)[1]
        while len(u)>3:
            u=self.exact(self.addp(self.f,self.mul(v,v),-1),u)
            u=self.mul(u,(pow(u[-1],-1,self.p),))
            v=self.div(self.addp((),v,-1),u)[1]
        return u,v
    def times(self,n,D):
        out=self.O
        while n:
            if n&1: out=self.add(out,D)
            n//=2
            if n: D=self.add(D,D)
        return out

def logdir(J):
    n,p,H=J.ord,J.p,J.H
    if not 5<=n<=450: return 0,0
    m=p*p; e,o=[-pow(h,-1,m)%m for h in H[1:3]]
    f=[1]
    for h in H[1:]: f=[(a+h*b)%m for a,b in zip(f+[0],[0]+f)]
    y=[1]; t=[]; inv0=pow(e*o,-1,m)
    for i in range(n):
        if i: y.append(((f[i] if i<6 else 0)-sum(y[k]*y[i-k] for k in range(1,i)))*pow(2,-1,m)%m)
        t.append((y[i]+((e+o)*t[i-1] if i else 0)-(t[i-2] if i>=2 else 0))*inv0%m)
    u=(n+4)//2-1; v=n+1-u
    coeff=np.r_[np.zeros(v,dtype=np.int64),np.array(t,dtype=np.int64)]
    A=coeff[v+np.arange(u,n)[:,None]-np.arange(v)[None,:]].copy()
    orig=A.copy(); r=0; piv=[]
    for j in range(v):
        if r==v-1: break
        ids=np.flatnonzero(A[r:,j]%p)
        if not len(ids): continue
        k=r+int(ids[0]); A[[r,k]]=A[[k,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,m)%m
        A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%m
        piv.append(j); r+=1
    if r!=v-1: return 0,0
    free,=set(range(v))-set(piv); V=np.zeros(v,dtype=np.int64); V[free]=1
    for i in reversed(range(r)): V[piv[i]]=-int(A[i]@V)%m
    assert np.all(orig@V%m==0)
    U=-np.convolve(V,t)[:u]%m
    def ev(C,z):
        s=0
        for a in reversed(C): s=(s*z+int(a))%m
        return s
    a=b=0
    for x,z in ((e,o),(o,e)):
        val,der=ev(V,x),(x-z)*ev(U,x)%p
        if val%p or not der: return 0,0
        t=val//p*pow(der,-1,p)%p
        a+=t; b+=t*x
    return a%p,b%p

def known(H,Js,B=2048):
    aa=np.arange(-B,B+1)
    filt=[]
    for J in Js[:14]:
        p=J.p
        vr=np.array([J.ch[prod(1+h*x for h in H[1:])%p]>=0 for x in range(p)])
        tab=np.zeros((p,p),dtype=bool); tab[0]=True
        for b in range(1,p): tab[b]=vr[np.arange(p)*pow(b,-1,p)%p]
        filt.append((p,tab[:,aa%p]))
    pts={None,*(-F(1,h) for h in H[1:]),F(0)}
    for b in range(1,B+1):
        keep=np.ones(len(aa),dtype=bool)
        for p,tab in filt: keep&=tab[b%p]
        for a in aa[keep].tolist():
            if gcd(a,b)!=1: continue
            z=b*prod(b+a*h for h in H[1:])
            if z>=0 and isqrt(z)**2==z: pts.add(F(a,b))
    return pts

def solve(H):
    c,E,G,tr,D=descent(H)
    Js=[Jac(H,p) for p in primerange(7,74) if len({h%p for h in H})==6]
    pts=known(H,Js)
    Ts=sorted(1/x for x in pts if x is not None and x)
    M=1; sat={}
    for ell in (3,5,7,11,13):
        nt=next((j for j in Js if j.p!=ell and j.N%ell),None)
        pr=next((j for j in Js if j.ex%ell==0 and (j.ex//ell)%j.ord),None)
        if pr and nt:
            M*=ell
            sat[ell]=((nt.p,nt.N),(pr.p,pr.N,pr.ord))
    print("H, bad-place (p, curve image size, dimension, cumulative constraint rank), surviving 2-classes:",
          H,tr,len(D),flush=True)
    print("Known finite T, odd modulus, saturation witnesses:",tuple(map(str,Ts)),M,sat,flush=True)
    rem=np.ones((len(D),M),dtype=bool); trace=[]
    branches={None,*(-F(1,h) for h in H[1:])}
    for J in Js:
        p=J.p; h=J.ex//gcd(J.ex,M)
        cnt=Counter()
        for x in pts:
            s=None if x is None or x.denominator%p==0 else x.numerator*pow(x.denominator,-1,p)%p
            cnt[s]+=1 if x in branches else 2
        u,w=logdir(J)
        masks=[sum((J.ch[v%p]<0)<<i for i,v in enumerate(d)) for d in D]
        unsafe={}
        for x,div in J.pts:
            if x is None: mask=0; branch=True
            else:
                vals=[(c*x-e)%p for e in E]
                branch=0 in vals
                if branch: vals[vals.index(0)]=prod(t for t in vals if t)%p
                mask=sum((J.ch[v]<0)<<i for i,v in enumerate(vals))
            vanish=((u if x is None else w-u*x)%p==0)
            bound=(1+int(vanish)*(2 if branch else 1))*(1 if branch else 2)
            if (u or w) and cnt[x]>=bound: continue
            unsafe.setdefault(mask,set()).add(J.times(h,div))
        step=J.times(h,J.P); cyc=[J.O]
        n=J.ord//gcd(h,J.ord)
        for _ in range(1,n): cyc.append(J.add(cyc[-1],step))
        assert M%n==0 and J.add(cyc[-1],step)==J.O
        for i,m in enumerate(masks):
            allowed=unsafe.get(m,set())
            rem[i]&=np.tile([v in allowed for v in cyc],M//n)
        trace.append((p,J.N,J.ord,u,w,int(rem.sum())))
        if not rem.any(): break
    print("Chabauty/MW sieve trace (p,#J,ord(P),log0,log1,remaining):",trace,flush=True)
    print("Complete certified T-list" if not rem.any() else "Partial T-list only",tuple(map(str,Ts)))
    good=[]
    for T in Ts:
        a,q=T.numerator,T.denominator
        if all((v:=a+q*h)>=0 and isqrt(v)**2==v for h in H): good.append((a,q))
    print("Normalized genuine six-hit parameters:",good)
    def hits(a,q): return tuple(i for i in range(57) if (z:=a+q*i)>=0 and isqrt(z)**2==z)
    W={(a+j*q,q) for a,q in good for j in range(H[-1]-56,1)}
    W.update((T.numerator+j*T.denominator,T.denominator) for T in Ts if T.denominator>10000
             for j in range(H[-1]-56,1))
    print("All directly containing windows: count, square-count histogram, strict wins:",
          len(W),sorted(Counter(len(hits(*w)) for w in W).items()),[(w,hits(*w)) for w in W if len(hits(*w))>12])
for H in targets: solve(H)
```
