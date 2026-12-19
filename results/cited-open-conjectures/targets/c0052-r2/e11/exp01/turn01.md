```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="schett6_"))
core = r'''
from functools import cache
from math import comb, gcd
from fractions import Fraction as Fr
from collections import defaultdict
import numpy as np
import sympy as sp

def canon(s,m):
    R=12+s
    return m if m<R else R+((m-R)&1)

def base(s,m,k):
    p=max(1,2*k-1,12+s-m)
    return p+((s-m-p)&1)

@cache
def layout(s,m):
    K=6+s
    return tuple((k,h,u) for k in range(1,K+1)
                 for h in range((s-m)&1,k+1,2) for u in range(K-k+1))

@cache
def loc(s,m):
    return {key:n for n,key in enumerate(layout(s,m))}

def term(s):
    out=np.zeros((len(layout(s,0)),4),dtype=object)
    for j in range(4):
        out[loc(s,0)[6+s,s+2*j,0],j]=1
    return out

# Bivariate numerators indexed by (power of a, power of H), with S=1.
U={(0,0):1,(2,0):1,(1,1):4}
V={(0,1):1,(2,1):1,(1,0):1}

def mul(x,y):
    z=defaultdict(int)
    for (a,h),v in x.items():
        for (b,i),w in y.items():
            z[a+b,h+i]+=v*w
    return dict(z)

@cache
def num(k,h):
    if not k: return {(0,0):1}
    if h: return mul(num(k-1,h-1),V)
    return mul(num(k-1,0),U)

@cache
def numerators(k,h,j):
    f=num(k,h)
    return (num(k+j,h+j),
            mul({(a,i):a*v for (a,i),v in f.items() if a},num(j,j)))

@cache
def den(d,n):
    if n<0 or n&1: return 0
    return comb(d+n//2-1,n//2) if d else int(n==0)

@cache
def extract(k,h,j,q):
    # X=[a^q]f V^j; Y=[a^q](a f') V^j.
    f,df=numerators(k,h,j)
    d=2*(k+j)
    x=[0]*(k+j+1); y=x.copy()
    for (a,i),v in f.items():
        x[i]+=v*den(d,q-a)
        if j: y[i]+=4*k*v*den(d+1,q-a-2)
    if j:
        for (a,i),v in df.items(): y[i]+=v*den(d,q-a)
    return tuple((i,X,Y) for i,(X,Y) in enumerate(zip(x,y)) if X or Y)

def matrix(s,m,r):
    K=6+s
    child=canon(s,m+r)
    il=loc(s,m)
    n=len(layout(s,child))
    empty=(m+r>=12+s and (m+r-s)%2==0)
    out=np.zeros((n+int(empty),len(il)),dtype=object)
    states=[(k,h,base(s,child,k),K-k,loc(s,child)[k,h,0])
            for k,h,u in layout(s,child) if not u]
    if empty: states.append((0,0,0,0,n))
    for k,h,p0,destdeg,start in states:
        vals=np.zeros((destdeg+1,len(il)),dtype=object)
        for j in range(min(r,K-k)+1):
            l=k+j; q=r-j
            if not l: continue
            entries=extract(k,h,j,q)
            if not entries: continue
            for z in range(destdeg+1):
                p=p0+2*z; e=p+1-2*k
                if j and e+q<j: continue
                t=(p+r-base(s,m,l))//2
                if t<0: continue
                mult=comb(e+q-1,j-1) if j else 1
                weights=[comb(t,u) for u in range(min(t,K-l)+1)]
                for i,X,Y in entries:
                    if j:
                        c,rem=divmod(mult*(e*X+Y),j)
                        assert not rem
                    else: c=X
                    if not c: continue
                    idx=il[l,i,0]
                    for u,w in enumerate(weights):
                        vals[z,idx+u]+=c*w
        for u in range(destdeg+1):
            out[start+u]=vals[0]
            vals=vals[1:]-vals[:-1]
    return out

@cache
def op(s,m,r,tail=False):
    if tail:
        assert r>=12+s
        mats=np.stack([matrix(s,m,r+2*j) for j in range(3*(6+s)+1)])
        blocks=[]
        while len(mats):
            blocks.append(mats[0].copy())
            mats=mats[1:]-mats[:-1]
        a=np.vstack(blocks)
    else:
        a=matrix(s,m,r)
    rr,cc=np.nonzero(a)
    rows,starts=np.unique(rr,return_index=True)
    return a.shape[0],rows,starts,cc,a[rr,cc]

def pull(s,m,r,W,tail=False):
    n,rows,starts,cols,values=op(s,canon(s,m),r,tail)
    out=np.zeros((n,4),dtype=object)
    if len(rows):
        out[rows]=np.add.reduceat(values[:,None]*W[cols],starts,axis=0)
    return out

def actual(parts):
    s=sum(parts)&1
    assert sum(parts)>=12+s
    W=term(s); m=0
    for r in reversed(parts):
        Z=pull(s,m,r,W)
        m+=r
        W=Z[:len(layout(s,canon(s,m)))]
    assert len(Z)==len(W)+1
    return tuple(map(int,Z[-1]))

def reduced(rows):
    ans=set()
    for line in rows:
        a=tuple(map(int,line))
        c=gcd(*a)
        if c: ans.add(tuple(x//c for x in a))
    return sorted(ans)

w=sp.Symbol("w")
@cache
def isolate(row,bits):
    A,B,C,E=row
    poly=sp.Poly.from_list([-E,C,-B,A],gens=w,domain=sp.ZZ)
    if poly.degree()<2: return None
    roots=[]
    for (l,h),mult in poly.intervals(eps=sp.Rational(1,2**bits)):
        roots.extend([(Fr(l),Fr(h))]*mult)
    if len(roots)!=poly.degree(): return None
    assert all(l>=0 for l,h in roots)
    if len(roots)==2: roots.append((None,None))
    return roots

def ev(row,x):
    A,B,C,E=row
    p,q=x.numerator,x.denominator
    return ((A*q-B*p)*q+C*p*p)*q-E*p**3

def choose(lo,hi):
    if hi is None: return lo+1
    if lo==hi: return lo
    mid=(lo+hi)/2
    for denmax in (16,64,256,1024,65536):
        f=mid.limit_denominator(denmax)
        if lo<f<hi: return f
    return mid

def separate(rows):
    rows=reduced(rows)
    assert all(min(D)>=0 for D in rows)
    if not rows: return ('yes','1','2',0)
    for bits in (14,32,80):
        # Intersect [root_1,root_2] for a and [root_2,root_3] for b.
        # Each endpoint is itself enclosed by an exact rational interval.
        lows=[[Fr(0),Fr(0)],[Fr(0),Fr(0)]]
        highs=[[None,None],[None,None]]
        for D in rows:
            roots=isolate(D,bits)
            if roots is None: return ('no: one cubic',D,len(rows))
            for j in range(2):
                for h in range(2):
                    lows[j][h]=max(lows[j][h],roots[j][h])
                    t=roots[j+1][h]
                    if t is not None and (highs[j][h] is None or t<highs[j][h]):
                        highs[j][h]=t
                L,H=lows[j][0],highs[j][1]
                if H is not None and (L>H or H<=0):
                    return ('no: disjoint',j,str(L),str(H),len(rows))
        if all(H[0] is None or L[1]<=H[0] for L,H in zip(lows,highs)):
            a,b=[choose(L[1],H[0]) for L,H in zip(lows,highs)]
            if 0<a<b and all(ev(D,a)<=0<=ev(D,b) for D in rows):
                return ('yes',str(a),str(b),len(rows))
    return ('unresolved endpoint',len(rows))
'''
(work/"core.py").write_text(core)
exec(core)
print("workspace",work,flush=True)
g=actual((2,3,3,1,4))
assert g==(1,3359,68050,50024),g
print("calibration",g,flush=True)
for s in (0,1):
    R=12+s
    for r in range(1,R+2):
        tail=r>=R
        result=separate(pull(s,0,r,term(s),tail))
        print("parity",s,"last block",r,"+2n" if tail else "fixed",result,flush=True)
```
