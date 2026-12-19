```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import gcd, lcm, prod, isqrt
from time import monotonic
import numpy as np

start=monotonic()
masks=[27171165726605335,55182298232946711,14083094710583879,11547363207282823,
99659754342975495,99092421408719947,92337059515212811,28165647129190411,
23679108194025619,6940121957944339,41940347057619987,55451120203614227,
41940347057621011,43347284411287587,91202876768004163,23234886160662595,
47358238387144717,74530395722563597,74415110176670005,85651955829047845,
81170897389503525,85577467112753669,84443180227895813]
def ix(m):return tuple(i for i in range(57) if m>>i&1)
def wt(m):return 2*(58-m.bit_length())
def canon(s):return min(tuple(i-s[0] for i in s),tuple(s[-1]-i for i in reversed(s)))
def weight(ms):return sum(map(wt,ms))
assert weight(masks)==94
rank11={(0,1,4,10,14),(0,3,4,10,13),(0,1,7,10,12),(0,1,4,10,11),
(0,1,10,11,14),(0,3,4,10,14),(0,1,5,7,9),(0,3,10,13,17),(0,1,2,6,9),
(0,1,4,8,17),(0,1,6,15,17),(0,2,4,13,18),(0,2,5,11,15),(0,2,11,12,15),
(0,3,4,10,15),(0,1,2,9,14),(0,1,4,7,14),(0,1,4,11,17),(0,1,5,12,13),
(0,2,3,11,16),(0,2,4,9,17),(0,1,3,6,10),(0,1,4,12,13),(0,1,14,15,17),
(0,2,3,7,12),(0,2,5,10,14),(0,2,6,14,17),(0,2,9,11,15),(0,3,4,11,15)}
ps=(7,11,13,17,19,23,29,31)
def forced(s,p):
    qr={i*i%p for i in range(1,p)}
    return not any(all((v+n)%p==0 or (((v+n)%p in qr)==sign) for n in s)
                   for sign in (False,True) for v in range(p))
fp={m:{p for p in ps if forced(ix(m),p)} for m in masks}
cover=defaultdict(set)
for m in masks:
    for s in combinations(ix(m),6):cover[canon(s)].add(m)
# Finish the two explicitly flagged historical reciprocal overlaps first.
old={(0,16,17,18,25,50),(0,18,25,26,27,50)}
print("Previously flagged reciprocal six-shapes: placement incidences",
      [(s,weight(cover.get(canon(s),()))) for s in sorted(old)],flush=True)

@lru_cache(None)
def primes(n):
    v=[]; p=2
    while p*p<=n:
        if n%p==0:
            v.append(p)
            while n%p==0:n//=p
        p+=1
    return tuple(v+([n] if n>1 else []))
def sf(n):
    return prod(p for p in primes(n) if val(n,p)%2)
def val(x,p):
    v=0
    while x%p==0:x//=p;v+=1
    return v
def model(s):
    k=lcm(*s[1:]); k*=sf(prod(k//n for n in s[1:]))
    R=tuple(-k//n for n in s[1:])
    y=isqrt(prod(-r for r in R))
    assert y*y==prod(-r for r in R) and list(R)==sorted(R)
    return R,y
def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D:D[k]=x;return
        x^=D[k]
@lru_cache(maxsize=200000)
def sym(x,p):
    assert x
    v=0
    while x%p==0:x//=p;v^=1
    return v|((x%8//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))<<1)

def jac_bound(R):
    # Split odd-degree 2-descent: norm-one five-tuples; coordinate i
    # has even valuation away from the differences involving branch i.
    # Sign classes at infinity are +---- and +++-- and their span.
    bad={2}
    for r,t in combinations(R,2):bad.update(primes(t-r))
    gs=[(-1,(1<<1)|(1<<2)),(-1,(1<<3)|(1<<4))]
    for p in sorted(bad):
        I=[i for i,r in enumerate(R) if any(i!=j and (r-t)%p==0 for j,t in enumerate(R))]
        for i in I[1:]:gs.append((p,(1<<i)|(1<<I[0])))
    eq={}; sat=0
    for p in sorted(bad):
        w=3 if p==2 else 2
        target=6 if p==2 else 4
        D={}
        def addrow(vals):
            a=[sym(z,p) for z in vals]
            assert a[0]^a[1]^a[2]^a[3]^a[4]==0
            insert(D,sum(z<<(i*w) for i,z in enumerate(a)))
        for r in R:
            addrow([r-t if r!=t else prod(r-z for z in R if z!=r) for t in R])
        addrow([-r for r in R])
        RR=tuple(4*r for r in R) if p==2 else R
        lim=max(val(t-r,p) for r,t in combinations(RR,2))+ (4 if p==2 else 2)
        for k in range(lim+1):
            if len(D)==target:break
            power=p**k
            for r in RR:
                for u in ((1,3,5,7) if p==2 else range(1,p)):
                    x=r+power*u
                    if x in RR:continue
                    a=[sym(x-t,p) for t in RR]
                    if not (a[0]^a[1]^a[2]^a[3]^a[4]):
                        insert(D,sum(z<<(i*w) for i,z in enumerate(a)))
                if len(D)==target:break
        assert len(D)<=target
        sat+=len(D)==target
        # The local Kummer image is isotropic for the sum of the five
        # Hilbert symbols. Every displayed local class therefore gives a
        # necessary equation even if the sampled image is incomplete.
        def hilb(a,b):
            if p==2:
                return (((a>>1)&1)*((b>>1)&1) ^ (a&1)*(((b>>1)^(b>>2))&1)
                        ^ (b&1)*(((a>>1)^(a>>2))&1))
            return ((a&1)*(b&1)*(p//2%2))^((a&1)*(b>>1))^((b&1)*(a>>1))
        for row in D.values():
            a=[row>>(i*w)&((1<<w)-1) for i in range(5)]
            assert all(not(sum(hilb(z,t>>(i*w)&((1<<w)-1)) for i,z in enumerate(a))&1)
                       for t in D.values())
            v=0
            for j,(g,mask) in enumerate(gs):
                z=sym(g,p)
                v|=(sum(hilb(a[i],z) for i in range(5) if mask>>i&1)&1)<<j
            insert(eq,v)
    h=len(gs)-len(eq)-4
    assert h>=0
    return h,len(gs),len(eq),sat,len(bad)

@lru_cache(None)
def field(p):
    chi=[0 if t==0 else 1 if pow(t,(p-1)//2,p)==1 else -1 for t in range(p)]
    nr=chi.index(-1)
    # In F_p2, the quadratic character is chi_p of the norm.
    return chi,nr
def jacorder(R,p):
    chi,nr=field(p)
    c1=p+1+sum(chi[prod(x-r for r in R)%p] for x in range(p))
    c2=p*p+1+sum(chi[prod((x-r)**2-nr*y*y for r in R)%p]
                  for x in range(p) for y in range(p))
    return (c1*c1+c2)//2-p
def detmod(a,p):
    mod=p*p; res=1
    for i in range(len(a)):
        v=np.flatnonzero(a[i:,i]%p)
        if not len(v):
            nz=np.argwhere(a[i:,i:]%p)
            if not len(nz):return 0 if i+1<len(a) else res*int(a[i,i])%mod
            j=i+int(nz[0,1])
            a[:,[i,j]]=a[:,[j,i]];res=-res
            v=np.flatnonzero(a[i:,i]%p)
        j=i+int(v[0])
        if j!=i:a[[i,j]]=a[[j,i]];res=-res
        t=int(a[i,i]);res=res*t%mod
        if i+1<len(a):
            k=(a[i+1:,i]*pow(t,-1,mod))%mod
            a[i+1:,i+1:]=(a[i+1:,i+1:]-k[:,None]*a[i,i+1:])%mod
    return res%mod

def transverse(R,y,p):
    # D=[(0,y)-infty], M=#J(F_p). (M+1)D is in theta mod p.
    # Test membership mod p^2 via the n Taylor jets of L((n+1)infty).
    # At a smooth theta point, a determinant of valuation one witnesses
    # a formal direction of MD not tangent to the curve. Since rank<=1,
    # no second rational point can occur in either +/-D residue disk.
    M=jacorder(R,p); n=M+1; mod=p*p
    f=[1]
    for r in R:f=[((f[j-1] if j else 0)-r*(f[j] if j<len(f) else 0))%mod
                   for j in range(len(f)+1)]
    a=np.zeros(n,dtype=np.int64);a[0]=y%mod
    inv=pow(2*y,-1,mod)
    for j in range(1,n):
        c=int(a[1:j]@a[j-1:0:-1]) if j>1 else 0
        a[j]=((f[j] if j<len(f) else 0)-c)*inv%mod
    d=(n+1)//2+1
    mat=a[np.arange(d,n)[:,None]-np.arange(n-d)]
    z=detmod(mat,p)
    assert z%p==0,(R,p,M,z)
    return M,z

jobs=[]
for s,ms in cover.items():
    short=any(canon(t) in rank11 for t in combinations(s,5))
    if not short:continue
    goods={p for p in ps if len({n%p for n in s})==6 and any(p in fp[m] for m in ms)}
    if not goods:continue
    jobs.append((-weight(ms),s[-1],len(primes(prod(s[1:]))),s,sorted(goods)))
jobs.sort()
live=set(masks); stat=Counter(); tried=0
for _,__,___,s,goods in jobs:
    if monotonic()-start>265:break
    ms=cover[s]&live
    if not ms:continue
    R,y=model(s); h,ng,ne,sat,bad=jac_bound(R);tried+=1;stat[h]+=1
    if h>1:continue
    for p in goods:
        cut={m for m in ms if p in fp[m]}
        if not cut:continue
        M,z=transverse(R,y,p)
        if not z:continue
        assert h==1
        print("NEW on current cohort: six indices, five roots, marked y, global generators/equations, saturated local images/places, p, #J(Fp), jet det mod p^2, masks, newly cut placements:",
              s,R,y,(ng,ne),(sat,bad),p,M,z,sorted(cut),weight(cut),flush=True)
        live-=cut;ms-=cut
        if not ms:break
    if not live:break
print("Rank-(1,1)-block extensions examined",tried,"rank-upper histogram",sorted(stat.items()),
      "newly excluded / remaining on the 94-placement cohort:",94-weight(live),weight(live),
      "remaining masks:",sorted(live),flush=True)
```
