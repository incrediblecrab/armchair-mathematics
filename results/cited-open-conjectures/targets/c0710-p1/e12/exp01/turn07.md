```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd, isqrt, prod
from operator import xor
from time import monotonic
import numpy as np

# Test the remaining Table 1 neighbours whose seven hits have NO
# rank-at-most-one sextet. An eighth hit supplies 21 new sextets.
# Excluding an eighth hit does not exclude its seed. Count the surviving
# eighth positions together in every possible 70-term window at the end.
clock = monotonic()
primes = [p for p in range(2,80) if all(p%i for i in range(2,isqrt(p)+1))]
qr = {p:{i*i%p for i in range(1,p)} for p in primes}
testp = [p for p in primes if p >= 7]
chars = {p:tuple(0 if not i else 1 if i in qr[p] else -1 for i in range(p))
         for p in primes}
shift = {(p,s,i):sum(1<<t for t in range(p) if chars[p][(t+i)%p] != -s)
         for p in testp for s in (-1,1) for i in range(p)}
def canon(T):
    T = sorted(T)
    g = gcd(*(i-T[0] for i in T))
    V = tuple((i-T[0])//g for i in T)
    return min(V,tuple(V[-1]-i for i in reversed(V)))

@lru_cache(None)
def model(S):
    opts = []
    for c in S:
        ds = [i-c for i in S if i != c]
        K = prod(ds)
        A = 1 if K>0 else -1
        for p in primes:
            if K%p: continue
            vv = []
            for v in ds:
                k = 0
                while v%p==0:
                    k += 1
                    v //= p
                vv.append(k)
            m = max(vv)
            A *= p**(m+((sum(vv)-m)&1))
        E = tuple(sorted(-A//d for d in ds))
        B = isqrt(A**5//K)
        assert B*B*K==A**5 and prod(-e for e in E)==B*B
        opts.append((max(map(abs,E)),B,c,A,E))
    _,B,c,A,E = min(opts)
    return c,A,E,B

def put(L,v):
    while v:
        i = v.bit_length()-1
        if i not in L:
            L[i] = v
            return
        v ^= L[i]

@lru_cache(maxsize=250000)
def cl(z,p):
    assert z
    k = 0
    while z%p==0:
        k ^= 1
        z //= p
    if p==2:
        return 4*k+2*(z%8 in (3,5))+(z%4==3)
    return 2*k+(z%p not in qr[p])

@lru_cache(None)
def bound(S):
    _,_,E,_ = model(S)
    tors = [tuple(e-f if f!=e else prod(e-z for z in E if z!=e)
                  for f in E) for e in E]
    bad = [p for p in primes if p==2 or len({e%p for e in E})<5]
    cols = [(1,-1,-1,-1,-1),(1,1,1,-1,-1)]
    for p in bad:
        for i in range(1,5):
            cols.append(tuple(p if j in (0,i) else 1 for j in range(5)))
    eq = {}
    for p in bad:
        w,goal = (3,6) if p==2 else (2,4)
        L = {}
        def pack(v):
            return sum(a<<(w*j) for j,a in enumerate(v))
        def record(v):
            assert reduce(xor,v)==0
            put(L,pack(v))
        for t in tors+[tuple(-e for e in E)]:
            record([cl(z,p) for z in t])
        def tryx(a,b=1):
            t = [a-b*e for e in E]
            if all(t):
                v = [cl(z,p)^cl(b,p) for z in t]
                if not reduce(xor,v): record(v)
        if p==2 and len(L)<goal:
            for d in (2,4):
                for i in (1,3,5,7): tryx(i,d)
        for e in E:
            if len(L)==goal: break
            depth = 0
            for f in E:
                if f==e: continue
                z,k=e-f,0
                while z%p==0:
                    k+=1
                    z//=p
                depth=max(depth,k)
            for k in range(depth+4):
                for u in ((1,3,5,7) if p==2 else range(1,p)):
                    tryx(e+u*p**k)
                if len(L)==goal: break
        if len(L)<goal:
            vals=range(1,8,2) if p==2 else range(p)
            for b in vals:
                for d in vals:
                    disc=(b*b-4*d)%p
                    if p!=2 and (not disc or disc in qr[p]): continue
                    v=[cl(e*e+b*e+d,p) for e in E]
                    if reduce(xor,v): continue
                    if p==2:
                        a0,a1=1,0
                        for e in E:
                            a0,a1=(-e*a0-d*a1)%8,(a0-(e+b)*a1)%8
                        if not any((i*i-d*j*j)%8==a0 and (2*i*j-b*j*j)%8==a1
                                   for i in range(8) for j in range(8)): continue
                    record(v)
                    if len(L)==goal: break
                if len(L)==goal: break
        assert len(L)<=goal
        if len(L)!=goal: continue
        z=[pack([cl(a,p) for a in v]) for v in cols]
        for j in sorted(L,reverse=True):
            z=[a^L[j] if a>>j&1 else a for a in z]
        for j in range(5*w):
            put(eq,sum(((a>>j)&1)<<i for i,a in enumerate(z)))
    r=len(cols)-len(eq)-4
    assert r>=0
    return r

@lru_cache(None)
def jet(S,p):
    _,A,E,B=model(S)
    if A*B%p==0 or len({e%p for e in E})!=5: return None
    if bound(S)==0: return (0,0,0)
    assert bound(S)==1
    chi=np.array(chars[p],dtype=np.int64)
    x=np.arange(p,dtype=np.int64)
    nr=next(i for i in range(2,p) if chars[p][i]<0)
    f=np.ones(p,dtype=np.int64)
    norm=np.ones((p,p),dtype=np.int64)
    for e in E:
        v=(x-e%p)%p
        f=f*v%p
        norm=norm*((v[:,None]**2-nr*x[None,:]**2)%p)%p
    c1=p+1+int(chi[f].sum())
    c2=p*p+1+int(chi[norm].sum())
    N=(c1*c1+c2)//2-p
    assert N%16==0
    ex=N//8
    M=p*p
    f=[1]
    for e in E:
        f=[(a-e*b)%M for a,b in zip([0]+f,f+[0])]
    y=[B%M]
    ii=pow(2*y[0],-1,M)
    def extend(k):
        while len(y)<=k:
            j=len(y)
            y.append(((f[j] if j<len(f) else 0)
                      -sum(y[t]*y[j-t] for t in range(1,j)))*ii%M)
    for n in range(5,ex+1):
        if ex%n: continue
        extend(n+1)
        d=n//2
        h=d-2
        odd=n&1
        rows=[[y[d+odd+i-j] for j in range(h)]
              +[(-y[d+odd+i-h] if odd else -int(i==0))%M] for i in range(h)]
        for k in range(h):
            ix=next((i for i in range(k,h) if rows[i][k]%p),None)
            if ix is None: break
            rows[k],rows[ix]=rows[ix],rows[k]
            v=pow(rows[k][k],-1,M)
            rows[k]=[a*v%M for a in rows[k]]
            for i in range(k+1,h):
                v=rows[i][k]
                if v: rows[i]=[(a-v*b)%M for a,b in zip(rows[i],rows[k])]
        else:
            b=[0]*h
            for i in reversed(range(h)):
                b[i]=(rows[i][-1]-sum(rows[i][j]*b[j] for j in range(i+1,h)))%M
            if odd: b.append(1)
            g0,g1,g2,g3=[(int(not odd and k==d)+sum(a*y[k-j] for j,a in enumerate(b)))%M
                          for k in range(n-2,n+2)]
            if g0%p or g1%p: continue
            assert g2%p
            u0=g0//p*pow(g2,-1,p)%p
            u1=(g1//p-u0*g3)*pow(g2,-1,p)%p
            l0=(u1-u0*y[1]*pow(y[0],-1,p))*ii%p
            l1=u0*ii%p
            return (n,l0,l1) if l1 else None
    raise AssertionError(("missing annihilating multiple",S,p,ex))

cal=canon((0,6,15,21,22,23))
assert bound(cal)==1 and jet(cal,19)==(48,6,3)
target=(0,1,6,8,11,19,23)
fam=set()
for old in target:
    for new in set(range(35))-set(target):
        T=sorted((set(target)-{old})|{new})
        fam.add(tuple(i-T[0] for i in T))
hard=sorted(P for P in fam if min(bound(canon(S)) for S in combinations(P,6))>=2)
assert len(hard)==15
print("sevens with no rank-one anchor, before adding an eighth hit:",hard,flush=True)

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z-=a

def extend_test(P,x):
    T=tuple(sorted(P+(x,)))
    aa,bb=T[0],T[-1]
    # The normalized sextet can use reflection and dilation. If p|q,
    # (a+qt)/(+/-hq) still has a pole for primitive (a,q).
    shapes=sorted({canon(S+(x,)) for S in combinations(P,5)},key=lambda s:(s[-1],s))
    opts={}
    for p in testp:
        opts[p]=[]
        for s in (-1,1):
            t=(1<<p)-1
            for i in T: t &= shift[p,s,i%p]
            opts[p].extend((s,j) for j in bits(t))
    order=sorted(testp,key=lambda p:(len(opts[p]),p))
    low=[]
    for S in shapes:
        if bound(S)>1: continue
        low.append(S)
        for p in order:
            if opts[p]: break
            w=jet(S,p)
            if w is not None: return "no translate",[(p,S,w,0,1,0)]
    if not low: return "no anchor",[]
    lo,hi=bb-69,aa+69
    windows=[((1<<70)-1)<<(s-lo) for s in range(lo,aa+1)]
    pool={(1<<(hi-lo+1))-1}
    trace=[]
    for p in order:
        if not opts[p]: continue
        S=next((s for s in low if jet(s,p) is not None),None)
        if S is None: continue
        masks=[sum(1<<(i-lo) for i in range(lo,hi+1) if chars[p][(i+j)%p]!=-s)
               for s,j in opts[p]]
        if len(pool)*len(masks)>20000: continue
        new=set()
        for m in pool:
            for b in masks:
                z=m&b
                if any((z&w).bit_count()>=14 for w in windows): new.add(z)
        trace.append((p,S,jet(S,p),len(masks),len(pool),len(new)))
        pool=new
        if not pool: return "intersection",trace
    return "modular survivor",trace

totals=Counter()
seed_results=Counter()
examples={}
for P in hard:
    if monotonic()-clock>240: break
    d=P[-1]
    live=set(P)
    hist=Counter()
    for x in range(d-69,70):
        if x in P: continue
        if monotonic()-clock>267: break
        cause,trace=extend_test(P,x)
        hist[cause]+=1
        if cause in ("no anchor","modular survivor"): live.add(x)
        examples.setdefault(cause,(P,x,trace))
    else:
        totals.update(hist)
        m,start=max((sum(s<=i<s+70 for i in live),s) for s in range(d-69,1))
        seed_results[m]+=1
        print("seed",P,"eighth-position outcomes",dict(hist),
              "surviving extras",sorted(live-set(P)),"max in one window",m,
              "attained at start",start,flush=True)
        continue
    print("time cutoff within seed; not counted:",P,dict(hist),flush=True)
    break
print("completed seeds",sum(seed_results.values()),"of",len(hard),
      "histogram of rigorous 70-window upper bounds",sorted(seed_results.items()))
print("eighth-position totals",dict(totals))
for cause,ex in examples.items(): print("example",cause,ex)
print("distinct sextet descents / disk computations",bound.cache_info().currsize,jet.cache_info().currsize)
```
