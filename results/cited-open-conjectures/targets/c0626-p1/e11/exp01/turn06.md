```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
import numpy as np

# Simultaneously impose all tagged relations on the heaviest 7, 8, 9
# directions, rather than asking whether just one line can be lifted.
# If c != 0, reserve a nonzero total coefficient outside the prefix.
# A tagged plane/space is admissible only if *every* vector in it
# and every translate by q*c passes the occupancy tests.
start=monotonic()
spectra=({1:16,2:7},{1:15,2:6,3:1},{1:16,2:5,4:1},{1:15,2:5,5:1})
F=(1<<48)-1
L=tuple((1+(1<<16)+(1<<32))*((1<<(16-j))-1) for j in range(16))
U=np.uint64

@lru_cache(None)
def ct(x):
    k,a,b=x
    return ((0 if k=="V" else a-b if k=="D" else a+b)%3,
            (a-b if k in ("V","S") else 0)%3)

@lru_cache(None)
def opts(x,d,cut):
    k,a,b=x
    if cut: a-=3*(a>=3); b-=3*(b>=3)
    return tuple(sorted({(i+j,(i-j if k in ("V","S") else 0)%3)
        for i in range(a+1) for j in range(b+1)
        if ((0 if k=="V" else i-j if k=="D" else i+j)-d)%3==0}))

def step(v,opts):
    w=0
    for j,t in opts:
        u=(v&L[j])<<j
        w|=((u<<(16*t))&F)|(u>>(48-16*t))
    return w

@lru_cache(140000)
def sector(xs,q,cut):
    if not xs: return 1
    x=xs[-1]
    return step(sector(xs[:-1],q,cut),opts(x,q*ct(x)[0]%3,cut))

@lru_cache(240)
def prefix(xs,cut):
    if not xs: return np.ones(1,dtype=U)
    x=xs[-1]; v=prefix(xs[:-1],cut)
    rows=[]
    for d in range(3):
        w=np.zeros_like(v)
        for j,t in opts(x,d,cut):
            u=(v&U(L[j]))<<U(j)
            w|=((u<<U(16*t))&U(F))|(u>>U(48-16*t))
        rows.append(w)
    return np.stack(rows,axis=1).reshape(-1)

@lru_cache(90000)
def match(v,n,tag):
    w=0
    for t in range(3):
        p=(v>>(16*((tag-t)%3)))&((1<<(n+1))-1)
        while p:
            b=p&-p; p-=b
            w|=1<<(16*t+n+1-b.bit_length())
    return U(w)

def shapes(S):
    weights=sorted(S)
    for a,b in product([i for i in weights if i%2],repeat=2):
        rem=Counter(S); rem[a]-=1; rem[b]-=1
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
        for xs in walk(0,()): yield ("V",a,b),xs

def root(v,xs,cut):
    h=sum(ct(x)[0]!=0 for x in xs)
    off=sum(ct(x)[1] for x in (v,)+xs)%3
    if h in (1,2) or (not h and off): return False
    for q in range(3) if h else (0,):
        t=16*(q*off%3)
        A=sector((v,)+xs,q,False)
        if A&(1<<(t+15)) or (q and A&(1<<(t+3))): return False
        if cut and sector((v,)+xs,q,True)&(1<<(t+6)): return False
    return True

@lru_cache(None)
def geom(m):
    Z=np.indices((3,)*m,dtype=np.int16).reshape(m,-1).T
    P=3**np.arange(m-1,-1,-1,dtype=np.int32)
    return Z,P,(-Z%3)@P

def allowed(v,ins,ext,cut):
    m=len(ins); Z,P,neg=geom(m)
    C=np.array([ct(x)[0] for x in ins],dtype=np.int16)
    out=sum(ct(x)[0]!=0 for x in ext)
    off=sum(ct(x)[1] for x in ins+ext)%3
    assert out or not C.any()
    A=prefix(ins,False)
    if cut: B=prefix(ins,True)
    good=np.ones((len(Z),3),dtype=bool)
    for q in range(3) if out else (0,):
        d=(Z+q*C)%3
        idx=d@P
        good[np.count_nonzero(d,axis=1)+(out if q else 0)<3]=False
        a=A[idx]; e=sector(ext,q,False)
        if cut: b=B[idx]; f=sector(ext,q,True)
        for t in range(3):
            n=(q*off-t)%3
            good[:,t]&=(a&(match(e,15,n)|match(e,3,n)))==0
            if cut: good[:,t]&=(b&match(f,6,n))==0
    good &= good[neg][:,[0,2,1]]
    good[0,0]=True
    return good

@lru_cache(None)
def pdata(m):
    Z,P,_=geom(m)
    # Index order is projected coefficients followed by tag. Enumerate
    # reduced bases in increasing order of their last nonzero coordinate.
    lines=[]
    for j in range(m):
        idx=np.flatnonzero((Z[:,j]==1)&(~Z[:,j+1:].any(axis=1)))
        lines.append((3*idx[:,None]+np.arange(3)).reshape(-1))
    return tuple(lines)

def subspace(good,ins,budget):
    m=len(ins); target=m-6; lines=pdata(m)
    arr=good.reshape((3,)*(m+1))
    Z,P,neg=geom(m)
    nodes=0
    class Limit(Exception): pass
    def search(g,j0,depth,pivs):
        nonlocal nodes
        flat=g.reshape(-1)
        for j in range(j0,6+depth+1):
            ids=lines[j]
            ids=ids[flat[ids]]
            if pivs and len(ids):
                ids=ids[~Z[ids//3][:,pivs].any(axis=1)]
            if not len(ids): continue
            if depth+1==target: return True
            if not depth:
                # A permutation of equal prefix types preserves the
                # allowed set. For fixed pivot, sort the preceding
                # coordinates inside each such group for the first row.
                for i in range(1,j):
                    if ins[i]==ins[i-1]:
                        ids=ids[Z[ids//3,i-1]<=Z[ids//3,i]]
            for k in ids:
                nodes+=1
                if nodes>budget: raise Limit
                z=tuple(int(x) for x in Z[k//3])+(int(k%3),)
                axes=tuple(i for i,t in enumerate(z) if t)
                ds=tuple(z[i] for i in axes)
                g1=g & np.roll(g,ds,axis=axes) & np.roll(g,tuple(-i for i in ds),axis=axes)
                if search(g1,j+1,depth+1,pivs+(j,)): return True
        return False
    try: return ("admits" if search(arr,0,0,()) else "excluded"),nodes
    except Limit: return "budget",nodes

def order(xs):
    a=sorted(xs,key=lambda x:(x[1]+x[2],min(x[1:]),x),reverse=True)
    nz=[i for i,x in enumerate(a) if ct(x)[0]]
    if nz: a.append(a.pop(nz[-1]))
    return tuple(a),bool(nz)

stats=Counter(); remaining=[]; unresolved=Counter()
for spec,S in enumerate(spectra):
    for v,xs in shapes(S):
        R=len(xs)
        if R>14 or not root(v,xs,spec!=0): continue
        a,c=order(xs)
        for m in range(7,min(R-int(c),9)+1):
            ins=a[:m]; ext=(v,)+a[m:]
            g=allowed(v,ins,ext,spec!=0)
            res,n=subspace(g,ins,150)
            stats[R,m,res]+=1
            if res=="excluded": break
        else:
            remaining.append((spec,v,xs))
            if res=="budget": unresolved[R]+=1
    print("spectrum",spec,"elapsed",round(monotonic()-start,1),flush=True)
for R in range(10,15):
    print("R",R,"(excluded,admits,undecided) by prefix size",
          [(m,)+tuple(stats[R,m,k] for k in ("excluded","admits","budget")) for m in (7,8,9)])
print("remaining by spectrum and R",sorted(Counter((s,len(x)) for s,v,x in remaining).items()))
print("first remaining:",remaining[:1])
```
