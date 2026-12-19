```python
from itertools import combinations as C, combinations_with_replacement as CR
from functools import reduce, lru_cache
from collections import Counter
from math import gcd, prod, isqrt
from hashlib import sha256
from time import monotonic
import numpy as np
from sympy import primerange

# Every 13-hit mask of span <=56 has a first and last hit. Test its
# actual span, so neither the earlier N=55 report nor the 230-mask list
# is needed. The same genus-two/forced-prime test is the only arithmetic
# pruning of a branch between its endpoint triples and its full mask.
start=monotonic()
K=13
P=tuple(map(int,primerange(59,998)))
def bits(it): return sum(1<<i for i in it)
def elems(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

# Direct check of the small-step exception to the 51-term window bound.
# Shift the first of the 13 squares to index 0. The thirteenth root
# is at least w+12, even when w=0.
ct=mx=0
for q in range(1,169):
    for w in range((56*q-144)//24+1):
        ct+=1
        mx=max(mx,sum(isqrt(z)**2==z for z in range(w*w,w*w+57*q,q)))
print("q<=168, span<=56: bounded (q,w) tested, max hits",ct,mx,flush=True)
bench=[i for i in range(58) if isqrt(1+24*i)**2==1+24*i]
print("benchmark indices through 57",bench,flush=True)

@lru_cache(None)
def fac(n):
    n=abs(n); assert n
    d=2; f={}
    while d*d<=n:
        while n%d==0: f[d]=1+f.get(d,0); n//=d
        d=3 if d==2 else d+2
    if n>1: f[n]=1
    return f

def canon(S):
    g=reduce(gcd,(i-S[0] for i in S))
    t=tuple((i-S[0])//g for i in S)
    return min(t,tuple(t[-1]-i for i in reversed(t)))

@lru_cache(None)
def model(S):
    opts=[]
    for s in S:
        ds=[i-s for i in S if i!=s]; L=prod(ds)
        r=[-L//d for d in ds]
        c=prod(p**(k//2) for p,k in fac(reduce(gcd,r)).items())
        r=tuple(z//(c*c) for z in r)
        opts.append((max(map(abs,r)),s,r,L,c,L*L//c**5))
    _,s,r,L,c,y=min(opts)
    assert prod(-v for v in r)==y*y
    return r,y

def ins(b,x):
    while x:
        k=x.bit_length()-1
        if k not in b: b[k]=x; return
        x^=b[k]

def loc(x,p):
    if p==-1: return int(x<0)
    assert x
    v=0
    while x%p==0: v^=1; x//=p
    if p==2: return v | ((x%4//2)<<1) | (int(x%8 in (3,5))<<2)
    return v | (int(pow(x%p,(p-1)//2,p)!=1)<<1)

def dual(a,p):
    if p==-1: return a
    if p==2: return (a>>2) | (a&2) | ((a&1)<<2)
    return ((a>>1)^((a&1)*(p%4//2))) | ((a&1)<<1)

@lru_cache(None)
def rankbound(S):
    r,y=model(S)
    ds=[fac(a-b) for j,a in enumerate(r) for b in r[:j]]
    G=[-1]+sorted({2}.union(*ds)); n=len(G); H={}
    tors=[tuple(a-b if a!=b else prod(a-z for z in r if a!=z) for b in r) for a in r]
    for p in G:
        w=1 if p==-1 else 3 if p==2 else 2
        A={}
        def add(vals,known=False):
            row=[loc(x,p) for x in vals]
            norm=reduce(int.__xor__,row,0)
            if known: assert norm==0
            if not norm: ins(A,sum(z<<(j*w) for j,z in enumerate(row)))
        for v in tors+[tuple(-z for z in r)]: add(v,True)
        if p==-1:
            for a in sorted(r)[::2]: add([1 if b<=a else -1 for b in r],True)
        elif len(A)<2*w:
            def fill():
                for k in range(max(d.get(p,0) for d in ds)+(8 if p==2 else 3)):
                    pk=p**k
                    for a in r:
                        for u in (range(1,16,2) if p==2 else range(1,p)):
                            x=a+pk*u
                            if x not in r: add([x-b for b in r])
                            if len(A)==2*w: return
            fill()
        assert len(A)<=2*w
        gs=[loc(a,p) for a in G]
        for v in A.values():
            h=[dual((v>>(w*j))% (1<<w),p) for j in range(5)]
            hv=sum(t<<(w*j) for j,t in enumerate(h))
            assert all((hv&t).bit_count()%2==0 for t in A.values())
            ins(H,sum((((h[j]^h[4])&t).bit_count()%2)<<(n*j+i)
                      for j in range(4) for i,t in enumerate(gs)))
    ub=4*n-len(H)-4
    assert ub>=0
    return ub

@lru_cache(None)
def chi(p):
    sq={t*t%p for t in range(1,p)}
    return tuple(0 if t==0 else 1 if t in sq else -1 for t in range(p))
@lru_cache(None)
def masks(p):
    L=chi(p)
    return tuple(sorted({bits(i for i in range(57) if L[(t+i)%p]!=-e)
                         for t in range(p) for e in (1,-1)}))
# Positive control: the actual 13-hit benchmark at span 57 passes
# the unbatched translate test at every prime in the requested range.
assert all(all(chi(p)[(pow(24,-1,p)+i)%p] in (0,chi(p)[24])
               for i in bench) for p in P)

def order(r,p):
    assert len({v%p for v in r})==5
    ch=np.array(chi(p),dtype=np.int64); x=np.arange(p,dtype=np.int64)
    d=(chi(p).index(-1)*x*x%p)[:,None]
    norm=np.ones((p,p),dtype=np.int64); f=np.ones(p,dtype=np.int64)
    for z in r:
        v=(x-z)%p; f=f*v%p; norm=norm*((v*v-d)%p)%p
    a=p+1+int(ch[f].sum()); b=p*p+1+int(ch[norm].sum())
    assert (a*a+b)%2==0
    return (a*a+b)//2-p

class Chart(Exception): pass
class Poly:
    def __init__(self,m): self.m=m
    def trim(self,a):
        while a and not a[-1]: a.pop()
        return a
    def add(self,a,b,s=1):
        return self.trim([((a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0))%self.m
                          for i in range(max(len(a),len(b)))])
    def mul(self,a,b):
        if not a or not b: return []
        t=[0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b): t[i+j]+=v*w
        return self.trim([v%self.m for v in t])
    def sc(self,a,k): return self.trim([v*k%self.m for v in a])
    def dv(self,a,b):
        assert b and b[-1]==1
        a=a[:]; q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            d=len(a)-len(b); z=a[-1]; q[d]=z
            for i,v in enumerate(b): a[d+i]=(a[d+i]-z*v)%self.m
            self.trim(a)
        return self.trim(q),a
    def rem(self,a,b): return self.dv(a,b)[1]
    def ex(self,a,b):
        q,r=self.dv(a,b); assert not r
        return q
    def unit(self,z):
        if gcd(z,self.m)!=1: raise Chart()
        return pow(z,-1,self.m)
    def inv(self,a,b):
        t=self.rem(a,b)+[0,0]
        if len(b)==2: return [self.unit(t[0])]
        assert len(b)==3
        h=(t[0]-b[1]*t[1])%self.m
        return self.sc([h,-t[1]],self.unit(t[0]*h+b[0]*t[1]**2))
    def red(self,u,v):
        if len(u)<=3: return u,v
        if len(u)==5:
            if len(v)!=4: raise Chart()
            self.unit(v[-1])
        w=self.ex(self.add(self.f,self.mul(v,v),-1),u)
        w=self.sc(w,self.unit(w[-1])); assert len(w)==3
        return w,self.rem(self.sc(v,-1),w)
    def dbl(self,A):
        u,v=A
        h=self.ex(self.add(self.f,self.mul(v,v),-1),u)
        h=self.rem(self.mul(h,self.inv(self.sc(v,2),u)),u)
        return self.red(self.mul(u,u),self.add(v,self.mul(u,h)))
    def plusP(self,A):
        u,v=A
        h=(self.y-(v[0] if v else 0))*self.unit(u[0])%self.m
        return self.red([0]+u,self.add(v,self.sc(u,h)))
    def setup(self,r,y):
        self.y=y%self.m; self.f=[1]
        for z in r: self.f=self.mul(self.f,[-z%self.m,1])
        D=([0,1],[self.y]); two=self.dbl(D); v=two[1]
        h=self.ex(self.add(self.f,self.mul(v,v),-1),[0,0,1])
        b=(h[0] if h else 0)*self.unit(2*self.y)%self.m
        self.memo={1:D,2:two,3:self.red([0,0,0,1],self.add(v,[0,0,b]))}
    def mult(self,n):
        if n not in self.memo:
            try: self.memo[n]=self.plusP(self.mult(n-1)) if n%2 else self.dbl(self.mult(n//2))
            except Chart: self.memo[n]=None
        if self.memo[n] is None: raise Chart()
        return self.memo[n]

@lru_cache(None)
def cert(S,p):
    assert rankbound(S)<=1
    r,y=model(S); n=order(r,p)
    A=Poly(p*p); F=Poly(p); A.setup(r,y)
    for k in range(3,130):
        try:
            u,v=A.mult(k); U,V=A.mult(n+k)
            u0=F.sc(u,1); v0=F.sc(v,1)
            assert u0==F.sc(U,1) and v0==F.sc(V,1)
            if len(u0)!=3 or (u0[1]**2-4*u0[0])%p==0: continue
            assert not A.rem(A.add(A.f,A.mul(v,v),-1),u)
            assert not A.rem(A.add(A.f,A.mul(V,V),-1),U)
            du=F.trim([((a-b)//p)%p for a,b in zip(U,u)])
            h=F.rem(F.mul(du,F.inv(F.sc(v0,2),u0)),u0)
            xh=F.rem([0]+h,u0)
            a=-(h+[0,0])[1]%p; b=-(xh+[0,0])[1]%p
            return (n,k,a,b) if b else None
        except Chart: pass
    return None

tot=Counter(); used=Counter(); unresolved=[]; sample=None; digest=sha256()
class Deadline(Exception): pass
def solve(B,A):
    global sample
    if monotonic()-start>266: raise Deadline
    assert B&A==B and B.bit_count()<=K<=A.bit_count()
    if A.bit_count()==K: B=A
    if B.bit_count()==K: A=B
    tot["nodes"]+=1
    parts=[A]
    for six in C(elems(B),6):
        s=canon(six)
        if rankbound(s)>1: continue
        choices=[]
        for p in P[:20]:
            ww=[w for w in masks(p) if w&B==B]
            choices.append((len(ww),p,ww))
        for _,p,ww in sorted(choices):
            nxt={z&w for z in parts for w in ww if (z&w).bit_count()>=K}
            keep=[]
            for m in sorted(nxt,key=lambda m:(-m.bit_count(),m)):
                if not any(m&v==m for v in keep): keep.append(m)
            if set(keep)==set(parts) or len(keep)>max(25,2*len(parts)+3): continue
            cf=cert(s,p)
            if cf is None: continue
            digest.update((repr((span,B,parts,six,p,cf,keep))+"\n").encode())
            used[p]+=1; tot["intersections"]+=1
            if span==56 and sample is None and not ww and not keep:
                sample=(tuple(elems(B)),six,s,p,model(s),cf)
            parts=keep
            if not parts: tot["closed"]+=1; return
        if parts!=[A]: break
    if B.bit_count()==K: unresolved.append((span,tuple(elems(B)))); return
    for z in parts:
        if z.bit_count()==K and B!=z: solve(z,z); continue
        avail=z
        for i in elems(z^B):
            if avail.bit_count()<K: break
            solve(B|(1<<i),avail)
            avail^=1<<i

# By Theorem 1(S) there are no 13 hits at spans <=51. After division by
# the maximal square factor of gcd(a,q), Table 2 caps every 51-term
# window at 10 for q>168. Thus at least 3 hits lie in each end block
# of length span-50. Their triples can include the endpoint itself.
for span in range(52,57):
    blocks=[(0,)+s for s in C(range(1,span-50),2)]
    cases=list(CR(blocks,2)); before=tot.copy(); completed=0
    try:
        for l,r in cases:
            B=bits(set(l)|{span-i for i in r})
            solve(B,(1<<(span+1))-1)
            completed+=1
    except Deadline:
        print("deadline at span",span,"completed",completed,"of",len(cases),flush=True)
        break
    print("span",span,"all",completed,"endpoint cases;",dict(tot-before),
          "cumulative unresolved",len(unresolved),"seconds",round(monotonic()-start,1),flush=True)
print("totals",dict(tot),"intersections by prime",sorted(used.items()))
print("rank and log caches",rankbound.cache_info(),cert.cache_info())
print("digest",digest.hexdigest(),"first span-56 direct certificate",sample)
print("unresolved",len(unresolved),unresolved[:5])
```
