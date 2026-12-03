```python
from pathlib import Path
import sys, os, time
work = Path(os.environ["SC7_WORK"]) if "SC7_WORK" in os.environ else next(Path(".").glob("schett7_*/engine.py")).resolve().parent
sys.path.insert(0,str(work))
src = r'''
from engine import *
from collections import Counter

def canon(par,k):
    lo=max(1,2*k-1)
    return lo+((par-lo)&1)

@cache
def layout(K,par):
    return [(k,h,n) for k in range(1,K+1) for h in range(par,k+1,2) for n in range(K-k+1)]

@cache
def matrix(K,par,r):
    # par is the size parity immediately AFTER inserting r
    old=layout(K,par)
    pre=par^(r&1)
    new=layout(K,pre)
    ix={t:i for i,t in enumerate(old)}
    T=np.zeros((len(new)+(pre==0),len(old)),dtype=object)
    rr=0
    groups=[(k,h,K-k+1) for k,h,n in new if not n]
    if pre==0:
        groups.append((0,0,1))
    for k,h,size in groups:
        p0=canon(pre,k) if k else 0
        block=T[rr:rr+size]
        for j in range(max(0,1-k),min(r,K-k)+1):
            l=k+j
            shifts=[(p0+2*n+r-canon(par,l))//2 for n in range(size)]
            for H in range(par,l+1,2):
                A,C=ac(k,h,j,r,H)
                if A==0 and C==0: continue
                pos=ix[l,H,0]
                for n,b in enumerate(shifts):
                    if b<0: continue
                    val=step(p0+2*n,r,k,h,l,H)
                    if val:
                        for t in range(min(b,K-l)+1):
                            block[n,pos+t]=val*comb(b,t)
        # forward differences, in-place from bottom
        for n in range(1,size):
            block[n:]=block[n:]-block[n-1:-1]
        rr+=size
    return T

def tosparse(T):
    return tuple(tuple((int(i),int(v[i])) for i in np.flatnonzero(v)) for v in T)

@cache
def trans(K,par,r,unbounded):
    if not unbounded:
        return tosparse(matrix(K,par,r))
    mats=np.stack([matrix(K,par,r+2*j) for j in range(3*K+1)])
    ret=[]
    for j in range(3*K+1):
        ret.extend(tosparse(mats[0]))
        mats=np.diff(mats,axis=0)
    return tuple(ret)

def apply(T,cols):
    # Pack four nonnegative coordinates for simultaneous exact dot products.
    mul=max((sum(abs(a) for i,a in row) for row in T),default=1)
    bits=2+(mul*max(max(v) for v in cols)).bit_length()
    mask=(1<<bits)-1
    packed=[sum(a<<(bits*j) for j,a in enumerate(v)) for v in cols]
    out=[]
    for row in T:
        val=sum(a*packed[i] for i,a in row)
        # Only the small-block canonical *differences* could in principle be signed.
        v=[]
        for j in range(4):
            t=val&mask
            if t>mask//2: t-=mask+1
            v.append(t)
            val=(val-t)>>bits
        assert val==0
        out.append(tuple(v))
    return out

def shift(K,par,m,rows):
    s=K-7
    if m>=14+s:
        return rows
    out=[]
    for z,(k,h,n) in enumerate(layout(K,par)):
        b=(base(s,m,k)-canon(par,k))//2
        if not b:
            out.append(rows[z]); continue
        out.append(tuple(sum(comb(b,t)*rows[z+t][i] for t in range(min(b,K-k-n)+1)) for i in range(4)))
    return out

def root(K):
    s=K-7
    return [tuple(int(k==K and h==s+2*j and n==0) for j in range(4)) for k,h,n in layout(K,s)]

def child(K,m,r,U,cols):
    par=(K-7-m)&1
    v=apply(trans(K,par,r,U),cols)
    pre=par^(r&1)
    size=len(layout(K,pre))
    if U:
        stride=size+(pre==0)
        empty=v[size::stride] if pre==0 else []
        check=[x for j in range(3*K+1) for x in v[j*stride:j*stride+size]]
        return None,check,empty
    return v[:size],shift(K,pre,m+r,v[:size]),v[size:] if m+r>=14+K-7 else []

# Fast exact menu first; approximate root intersections only to propose additional exact witnesses.
menus={K:[set(Fraction(1,q) for q in (8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,28,32,36,40,44,48,55,64,75,90,110,150)),
          set(Fraction(x) for x in ('1/4','1/3','2/5','1/2','3/5','2/3','3/4','1','4/3','2'))] for K in (7,8)}

def fastpair(K,V):
    A,B=menus[K]
    a=next((x for x in sorted(A,reverse=True) if all(ev(v,x)<=0 for v in V)),None)
    if a:
        b=next((x for x in sorted(B) if x>a and all(ev(v,x)>=0 for v in V)),None)
        if b: return a,b
    ab=separators(V)
    if ab:
        A.add(ab[0]); B.add(ab[1])
    return ab
'''
(work/"pull.py").write_text(src)
from pull import *
for K in (7,8):
    R=K+7
    missing=[]
    for r in range(1,R+2):
        c,V,E=child(K,0,r,r>=R,root(K))
        if r<R:
            assert V==first(K-7,r)
        else:
            assert sorted(V)==sorted(mixed([first(K-7,r+2*n) for n in range(3*K+1)]))
        if not fastpair(K,V): missing.append((r,c))
    tic=time.monotonic()
    miss2=[]
    ecount=0
    for m,c in missing:
        fail=[]
        for r in range(1,R+2):
            u,V,E=child(K,m,r,r>=R,c)
            if E:
                ecount+=1
                assert fastpair(K,E), (K,m,r,E)
            if not fastpair(K,V): fail.append(r)
        miss2.extend((r,m) for r in fail)
        print("K",K,"last",m,"unresolved preceding blocks",fail,flush=True)
    print("depth 2",K,"unresolved",len(miss2),"empty groups",ecount,"seconds",round(time.monotonic()-tic,2),flush=True)
```

