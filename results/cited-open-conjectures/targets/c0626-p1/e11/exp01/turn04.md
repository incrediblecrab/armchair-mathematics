```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
import numpy as np

# Two disjoint zero triples rule out avoidance. Starting with two of them,
# the available block-union lengths are 0,3,6. While these cover 0,3,...,a
# with a<15, apply D(C3^8)=17 to 17 remaining augmented terms (g,1).
# The new block has length b in {3,6,9,12,15}. If a+b<15 then b<=a+3,
# and the available interval grows; otherwise 15 is obtained. There are
# always >=18 remaining terms until this finishes. Starting with disjoint
# blocks of sizes 3,6 works too (available lengths 0,3,6,9).
# Accordingly there are only four possible multiplicity spectra.
spectra = {
    "no triple": {1:16,2:7},
    "triple": {1:15,2:6,3:1},
    "quadruple": {1:16,2:5,4:1},
    "quintuple": {1:15,2:5,5:1},
}
start=monotonic()
FULL=(1<<48)-1
LANES=1+(1<<16)+(1<<32)
LOW=tuple(LANES*((1<<(16-j))-1) for j in range(16))
Z=np.indices((3,)*7,dtype=np.int16).reshape(7,-1).T
POW=np.array([3**i for i in range(6,-1,-1)],dtype=np.int16)
NEG=((-Z)%3)@POW
WT=np.count_nonzero(Z,axis=1)
TAG=np.arange(3)
def ct(x):
    k,a,b=x
    c=0 if k=="V" else a-b if k=="D" else a+b
    t=a-b if k in ("V","S") else 0
    return c%3,t%3

@lru_cache(None)
def options(x,d,cut):
    k,a,b=x
    if cut:
        a-=3*(a>=3)
        b-=3*(b>=3)
    out=set()
    for i in range(a+1):
        for j in range(b+1):
            c=0 if k=="V" else i-j if k=="D" else i+j
            t=i-j if k in ("V","S") else 0
            if (c-d)%3==0:
                out.add((i+j,t%3))
    return tuple(sorted(out))

def step(v,opts):
    w=0
    for j,t in opts:
        u=(v&LOW[j])<<j
        rot=16*t
        w |= ((u<<rot)&FULL)|(u>>(48-rot))
    return w

@lru_cache(120000)
def sector(xs,q,cut):
    if not xs: return 1
    x=xs[-1]
    return step(sector(xs[:-1],q,cut),options(x,q*ct(x)[0]%3,cut))

@lru_cache(4000)
def prefix(xs,cut):
    if not xs: return np.ones(1,dtype=np.uint64)
    v=prefix(xs[:-1],cut)
    vals=[step(v,options(xs[-1],d,cut)) for d in range(3)]
    return np.stack([np.broadcast_to(z,v.shape) for z in vals],axis=1).reshape(-1)

@lru_cache(50000)
def match(v,n,tag):
    w=0
    for t in range(3):
        part=(v>>(16*((tag-t)%3)))&((1<<(n+1))-1)
        while part:
            b=part&-part
            w |= 1<<(16*t+n-(b.bit_length()-1))
            part-=b
    return np.uint64(w)

# Enumerate the cap geometry within each plane through the marked line.
# D=(p,h),(-p,-h); S=(p,h+1),(p,h-1); I=(p,h).
# Arbitrary pair-only directions, coincidences with W, and pairs at
# the marks themselves are included. Equal local types are unordered.
def shapes(S):
    weights=sorted(S)
    for a,b in product([i for i in weights if i%2],repeat=2):
        rem=Counter(S)
        rem[a]-=1; rem[b]-=1
        if min(rem.values())<0: continue
        uv=[(k,i,j) for i in weights for j in weights
            for k in ("D","S") if (k=="S" or i>=j) and rem[i] and rem[j]]
        def walk(idx,ds):
            yield ds+tuple(("I",i,0) for i in weights for _ in range(rem[i]))
            for t in range(idx,len(uv)):
                k,i,j=uv[t]
                if rem[i]>0 and rem[j]>int(i==j):
                    rem[i]-=1; rem[j]-=1
                    yield from walk(t,ds+(uv[t],))
                    rem[i]+=1; rem[j]+=1
        for xs in walk(0,()):
            yield ("V",a,b),xs

def root(v,xs,cut):
    C=[ct(x)[0] for x in xs]
    h=sum(c!=0 for c in C)
    off=sum(ct(x)[1] for x in (v,)+xs)%3
    if h in (1,2) or (not h and off): return "total"
    for q in (0,1,2):
        t=16*(q*off%3)
        A=sector((v,)+xs,q,False)
        if (A>>(t+15))&1: return "15"
        if h and q and (A>>(t+3))&1: return "noncap"
        if cut and ((sector((v,)+xs,q,True)>>(t+6))&1): return "3+6"
    return None

# At least one relation z is supported on any chosen seven projected
# directions. Choose seven heavy directions, leaving some nonzero c_i
# outside if c != 0, so that z is independent of the total relation c.
# For each z test ALL three possible midpoint tag evaluations and the
# whole plane <z,c>, not just the individual proposed relation.
def seven(v,xs,cut):
    ordered=sorted(xs,key=lambda x:(x[1]+x[2],min(x[1:]),x),reverse=True)
    nz=[i for i,x in enumerate(ordered) if ct(x)[0]]
    if nz and nz[-1]<7:
        ordered.append(ordered.pop(nz[-1]))
    ins=tuple(sorted(ordered[:7]))
    ext=(v,)+tuple(sorted(ordered[7:]))
    C=np.array([ct(x)[0] for x in ins],dtype=np.int16)
    outwt=sum(ct(x)[0]!=0 for x in ext)
    off=sum(ct(x)[1] for x in ordered+( [v] ))%3
    pref=prefix(ins,False)
    small=prefix(ins,True) if cut else None
    good=np.broadcast_to((WT>=3)[:,None],(len(Z),3)).copy()
    for q in (0,1,2) if nz else (0,):
        D=(Z+q*C)%3
        idx=D@POW
        wt=np.count_nonzero(D,axis=1)+(outwt if q else 0)
        good[wt<3,:]=False
        A=pref[idx]
        E=sector(ext,q,False)
        if cut:
            B=small[idx]; F=sector(ext,q,True)
        for t in range(3):
            need=(q*off-t)%3
            # A 3-zero with a nonzero direction-coefficient vector is
            # automatically three distinct points, hence cannot be in a cap.
            M=match(E,15,need)|match(E,3,need)
            good[:,t]&=(A&M)==0
            if cut: good[:,t]&=(B&match(F,6,need))==0
        if not good.any(): return 0
    good &= good[NEG][:,(-TAG)%3]
    return int(good.sum())//2

counts=Counter()
mins={}
for label,S in spectra.items():
    for v,xs in shapes(S):
        R=len(xs)
        fail=root(v,xs,label!="no triple")
        if fail:
            counts[label,R,fail]+=1
            continue
        k=seven(v,xs,label!="no triple")
        counts[label,R,"line survives" if k else "no line"]+=1
        if k and (R not in mins or k<mins[R][0]):
            mins[R]=(k,label,v,xs)
    print("finished",label,"seconds",round(monotonic()-start,1),flush=True)
keys=("total","15","noncap","3+6","no line","line survives")
print("counts by total nonvertical direction count; columns:",keys)
for r in sorted({r for s,r,k in counts}):
    print(r,*[sum(counts[s,r,k] for s in spectra) for k in keys])
print("by multiplicity spectrum")
for s in spectra:
    print(s,*[sum(counts[s,r,k] for r in range(22)) for k in keys])
print("minimum positive #admissible tagged lines per stratum (not full lifts):",
      [(r,mins[r][0]) for r in sorted(mins)])
if mins: print("first unresolved profile:",mins[min(mins)])
```
