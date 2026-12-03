```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
import numpy as np

start = monotonic()
spectra = (
    ("double", {1:16, 2:7}),
    ("triple", {1:15, 2:6, 3:1}),
    ("quad",   {1:16, 2:5, 4:1}),
    ("quint",  {1:15, 2:5, 5:1}),
)
# Two disjoint triples force a 15-zero: start with available lengths
# 0,3,6 and extract a further augmented zero from 17 remaining terms
# using D(C3^8)=17. Its length is 3,6,9,12,15; either 15 is reached
# or the available interval grows. The same applies starting with 3,6.
FULL=(1<<48)-1
LANES=1+(1<<16)+(1<<32)
LOW=tuple(LANES*((1<<(16-j))-1) for j in range(16))
U=np.uint64

@lru_cache(None)
def ct(x):
    k,a,b=x
    return ((0 if k=="V" else a-b if k=="D" else a+b)%3,
            (a-b if k in ("V","S") else 0)%3)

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
            if (c-d)%3==0: out.add((i+j,t%3))
    return sorted(out)

def scalar_step(v,opts):
    w=0
    for j,t in opts:
        u=(v&LOW[j])<<j
        rot=16*t
        w|=((u<<rot)&FULL)|(u>>(48-rot))
    return w

def array_step(v,opts):
    # Every branch, including empty occupancy sectors, stays uint64.
    w=np.zeros_like(v,dtype=np.uint64)
    for j,t in opts:
        u=(v&U(LOW[j]))<<U(j)
        rot=16*t
        w|=((u<<U(rot))&U(FULL))|(u>>U(48-rot))
    return w

@lru_cache(140000)
def sector(xs,q,cut):
    if not xs: return 1
    x=xs[-1]
    return scalar_step(sector(xs[:-1],q,cut),options(x,q*ct(x)[0]%3,cut))

@lru_cache(2000)
def prefix(xs,cut):
    if not xs: return np.ones(1,dtype=np.uint64)
    v=prefix(xs[:-1],cut)
    return np.stack([array_step(v,options(xs[-1],d,cut)) for d in range(3)],
                    axis=1).reshape(-1)

@lru_cache(60000)
def match(v,n,tag):
    w=0
    for t in range(3):
        part=(v>>(16*((tag-t)%3)))&((1<<(n+1))-1)
        while part:
            b=part&-part
            w|=1<<(16*t+n-(b.bit_length()-1))
            part-=b
    return U(w)

# Check the array/tree encoding against scalar occupancy convolution,
# including impossible sectors and extraction of the unique triple.
test=(("D",2,1),("I",1,0),("S",3,1),("I",2,0))
for cut in (False,True):
    ref=[]
    for ds in product(range(3),repeat=len(test)):
        y=1
        for x,d in zip(test,ds): y=scalar_step(y,options(x,d,cut))
        ref.append(y)
    assert np.array_equal(prefix(test,cut),np.array(ref,dtype=np.uint64))

def shapes(S):
    weights=sorted(S)
    for a,b in product([i for i in weights if i%2],repeat=2):
        rem=Counter(S)
        rem[a]-=1; rem[b]-=1
        if min(rem.values())<0: continue
        uv=[(k,i,j) for i in weights for j in weights for k in ("D","S")
            if (k=="S" or i>=j) and rem[i] and rem[j]]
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
    for q in range(3) if h else (0,):
        t=16*(q*off%3)
        A=sector((v,)+xs,q,False)
        if (A>>(t+15))&1: return "15"
        if h and q and (A>>(t+3))&1: return "noncap"
        if cut and ((sector((v,)+xs,q,True)>>(t+6))&1): return "3+6"
    return None

@lru_cache(None)
def geom(n):
    z=np.indices((3,)*n,dtype=np.int16).reshape(n,-1).T
    pow3=np.array([3**i for i in range(n-1,-1,-1)],dtype=np.int16)
    return z,pow3,(-z%3)@pow3,np.count_nonzero(z,axis=1)

def line_screen(v,xs,cut):
    ordered=sorted(xs,key=lambda x:(x[1]+x[2],min(x[1:]),x),reverse=True)
    nz=[i for i,x in enumerate(ordered) if ct(x)[0]]
    if len(ordered)<7:
        return None
    if nz and nz[-1]<7 and len(ordered)>7:
        ordered.append(ordered.pop(nz[-1]))
    ins=tuple(sorted(ordered[:7]))
    ext=(v,)+tuple(sorted(ordered[7:]))
    C=np.array([ct(x)[0] for x in ins],dtype=np.int16)
    outwt=sum(ct(x)[0]!=0 for x in ext)
    off=sum(ct(x)[1] for x in (v,)+xs)%3
    if nz and not outwt:
        # The total relation alone already accounts for the required
        # dimension at R=7. Do not demand a second independent relation.
        assert len(xs)==7
        return None
    Z,pow3,neg,wt=geom(7)
    pref=prefix(ins,False)
    small=prefix(ins,True) if cut else None
    good=np.broadcast_to((wt>=3)[:,None],(len(Z),3)).copy()
    for q in range(3) if nz else (0,):
        D=(Z+q*C)%3
        idx=D@pow3
        weights=np.count_nonzero(D,axis=1)+(outwt if q else 0)
        good[weights<3]=False
        A=pref[idx]
        E=sector(ext,q,False)
        if cut:
            B=small[idx]; F=sector(ext,q,True)
        for t in range(3):
            need=(q*off-t)%3
            good[:,t]&=(A&(match(E,15,need)|match(E,3,need)))==0
            if cut: good[:,t]&=(B&match(F,6,need))==0
        if not good.any(): return 0
    good &= good[neg][:,[0,2,1]]
    return int(good.sum())//2

counts=Counter()
mins={}
full8=[]
for label,S in spectra:
    seen=0
    for v,xs in shapes(S):
        seen+=1
        R=len(xs)
        fail=root(v,xs,label!="double")
        if fail:
            counts[label,R,fail]+=1
            continue
        k=line_screen(v,xs,label!="double")
        status="rank automatic" if k is None else "line survives" if k else "no line"
        counts[label,R,status]+=1
        if k and (R not in mins or k<mins[R][0]):
            mins[R]=(k,label,v,xs)
        if k and R==8 and any(ct(x)[0] for x in xs):
            full8.append((k,label,v,xs))
    print("finished",label,"profiles",seen,"seconds",round(monotonic()-start,1),flush=True)

keys=("total","15","noncap","3+6","no line","line survives","rank automatic")
print("counts by total nonvertical direction count; columns:",keys)
for r in sorted({r for s,r,k in counts}):
    print(r,*[sum(counts[s,r,k] for s,_ in spectra) for k in keys])
print("by multiplicity spectrum")
for s,_ in spectra:
    print(s,*[sum(counts[s,r,k] for r in range(22)) for k in keys])
print("minimum positive #admissible tagged lines per stratum:",
      [(r,mins[r][0]) for r in sorted(mins)])
if mins: print("first unresolved profile:",mins[min(mins)])
print("R=8 profiles admitting a full-rank tagged plane including nonzero total:",len(full8))
if full8: print("first for independent coefficient certification:",full8[0])
```
