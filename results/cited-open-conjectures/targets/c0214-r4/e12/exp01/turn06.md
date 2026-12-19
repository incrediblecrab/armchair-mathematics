```python
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from random import Random
from time import monotonic

@lru_cache(maxsize=384)
def derivative(D):
    den = lcm(*range(1,D+1))
    w = [0]*D
    acc = 0
    for t in range(D,0,-1):
        acc += (-1)**(t-1)*comb(D,t)*(den//t)
        w[t-1] = acc
    return den,w

@lru_cache(maxsize=384)
def seq(a,m,D):
    assert min(a,m)>=0 and D>0
    i = max(0,m-a)
    if i>=D:
        return (0,)*D
    v = [0]*i+[comb(a+i,m)]
    for x in range(a+i+1,a+D):
        v.append(v[-1]*x//(x-m))
    assert len(v)==D
    return tuple(v)

def prepare(L,M,D):
    r,k = len(L),len(M)
    assert 0<k<r and L[1]==L[0]-1 and M[0]<=L[0]-2
    assert all(L[i+1]>=M[i] and L[i]>M[i] for i in range(k))
    g = [0]*r
    for i in range(r-2,-1,-1):
        if i<k:
            g[i+1] = -sum(comb(L[j]-M[i]+j-i-1,j-i-1)*g[j]
                          for j in range(i+2,r) if L[j]>=M[i])
        else:
            g[i+1] = (-1)**(i-k)-sum(comb(L[j]+j-i-2,j-i-1)*g[j]
                                     for j in range(i+2,r))
    tail = [0]*D
    for j in range(2,r):
        if g[j]:
            v = seq(L[j]-1+j-k,L[j]-1,D)
            tail = [x+g[j]*y for x,y in zip(tail,v,strict=True)]
    return g[1],tail

def slope(b,k,e,h,prep,extra=0):
    s = b+e
    D = 2*(s+h)-1+extra
    G,tail = prep
    assert len(tail)>=D, (len(tail),D,b,k,e,h)
    q = tail[:D]
    if G:
        a = seq(s-2-k,s-3,D)
        c = seq(s-2-k,s+h-2,D)
        sig = (-1)**h
        q = [z+G*(x+sig*y) for z,x,y in zip(q,a,c,strict=True)]
    p = seq(s-1-k,s+h-1,D)
    den,w = derivative(D)
    P,Q,A = 0,1,0
    for x,y,v in zip(p,q,w,strict=True):
        A += v*(x*Q-y*P)
        P += x
        Q += y
    return Fraction((-1)**(h+k)*A,den)

oldL = (28,27,26,19,18,17,16,15,14,13,12,11,10,9,7,6,5,3)
oldM = (26,21,19,15,14,10,9,8,7,6,5,4,3,2,1)
p = prepare(oldL,oldM,2*(28+2+96)+1)
v = slope(28,len(oldM),2,96,p)
assert v==slope(28,len(oldM),2,96,p,2)
assert v==Fraction(92507923517047091,14278287152530801839511895058892656000)
print("corrected contraction vs independent 302-cell chain vector:",v,flush=True)

arms = sorted({(2,2),(2,23),(23,2),(2,48),(48,2),(2,96),(96,2),
               (2,160),(160,2),(16,16),(32,32),(48,48),(64,64)} |
              {(e,96-e) for e in (2,5,12,24,36,48,60,72,84,91,94)})
maxsum = max(e+h for e,h in arms)
rng = Random(7102611)

def random_core(i):
    b = rng.randint(15,80) if i%10 else rng.randint(81,150)
    r = rng.randint(7,min(b,48))
    k = rng.randint(1,r-2)
    L = (b,b-1)+tuple(sorted(rng.sample(range(1,b-1),r-2),reverse=True))
    M = []
    for j in range(k):
        hi = min(L[j+1],L[j]-1,M[-1]-1 if j else b-2)
        lo = k-j
        if i%4==0 or rng.randrange(3)==0:
            lo = max(lo,hi-rng.randint(0,3))
        M.append(rng.randint(lo,hi))
    return L,tuple(M)

def run():
    start = monotonic()
    seen = set()
    least = None
    tested = beyond = increasing = comparisons = 0
    zeros = extra_checks = 0
    maxwidth = maxn = maxdiag = 0
    best96 = {}
    while len(seen)<3500 and monotonic()-start<180:
        L,M = random_core(len(seen)+1)
        if (L,M) in seen:
            continue
        seen.add((L,M))
        b,k = L[0],len(M)
        D = 2*(b+maxsum)-1
        prep = prepare(L,M,D+2)
        vals = {}
        for e,h in arms:
            s = slope(b,k,e,h,prep)
            vals[e,h] = s
            tested += 1
            if len(seen)<=4 or (len(seen)%37==0 and (e,h)==(2,160)):
                assert s==slope(b,k,e,h,prep,2)
                extra_checks += 1
            if s<0:
                t = b+e
                la = tuple(range(t+h,t,-1))+(t,t-1)+L[2:]
                mu = tuple(range(t+h-2,t-2,-1))+M
                print("REQUIRES INDEPENDENT CHAIN CERTIFICATE",L,M,e,h,
                      "lambda",la,"mu",mu,"slope",s,flush=True)
                return
            zeros += s==0
            obj = (s,L,M,e,h)
            if least is None or obj<least:
                least = obj
            maxwidth = max(maxwidth,b+e+h)
            maxn = max(maxn,sum(L)-sum(M)+2*(e+h))
            maxdiag = max(maxdiag,len(L)-k)
            beyond += b+e+h>14
        for (e,h),s in vals.items():
            for (f,j),t in vals.items():
                if (e==f and h<j) or (h==j and e<f):
                    comparisons += 1
                    increasing += s<t
        e96 = min((e for e,h in arms if e+h==96),key=lambda e:vals[e,96-e])
        best96[e96] = best96.get(e96,0)+1
        if len(seen)%500==0:
            print("progress",len(seen),tested,round(monotonic()-start,1),flush=True)
    print("seed",7102611,"cores",len(seen),"arm pairs",len(arms),"exact slopes",tested,
          "width>14",beyond,"zero",zeros,"negative",0,"max width",maxwidth,
          "max cells",maxn,"max diagonal cells",maxdiag,flush=True)
    print("coordinatewise increases/comparisons",increasing,comparisons,
          "least-slope east length at fixed total 96",sorted(best96.items()),
          "redundant interpolation checks",extra_checks,flush=True)
    print("least (slope, core lambda, core mu, east, north)",least,
          "seconds",round(monotonic()-start,1),flush=True)

run()
```
