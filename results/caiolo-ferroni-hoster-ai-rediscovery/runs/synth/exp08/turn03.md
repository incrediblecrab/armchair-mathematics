```python
from functools import cache
from math import comb
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
import time

# Each geometry is a table of (rank, strict superflat type multiplicities).
@cache
def G(n,i):
    if i==0 or i==n: return 1
    return G(n-1,i-1)+(G(n-1,i)<<i)

@cache
def pg(n):
    return tuple((i,tuple((j,G(n-i,j-i)) for j in range(i+1,n+1))) for i in range(n+1))

@cache
def circ(m):
    return tuple((i,tuple((j,comb(m-i,j-i) if j<m-1 else 1) for j in range(i+1,m)))
                 for i in range(m))

@cache
def split(a,b):
    return tuple((i+j,tuple((u*(b+1)+v,G(a-i,u-i)*G(b-j,v-j))
                            for u in range(i,a+1) for v in range(j,b+1) if u+v>i+j))
                 for i in range(a+1) for j in range(b+1))

def joinbasis(B,x):
    for b in B: x=min(x,x^b)
    if x==0: return B
    return tuple(sorted([min(b,b^x) for b in B]+[x],reverse=True))

@cache
def seed(q):
    pts=[]
    for y in range(16):
        a,b,c,d=[(y>>i)&1 for i in range(4)]
        pts.append(1+2*y+32*a*b+64*a*c+128*(a*d if q==0 else b*c))
    spans={()}
    for v in pts: spans.update([joinbasis(B,v) for B in spans])
    flats=sorted(((len(B),sum(1<<j for j,v in enumerate(pts) if joinbasis(B,v)==B))
                  for B in spans),reverse=True)
    mask=np.array([m for r,m in flats],dtype=np.int64)
    typ=[]; lut={}; kinds=[]
    for i,(r,m) in enumerate(flats):
        key=(r,tuple(sorted(Counter(typ[t] for t in np.flatnonzero((mask[:i]&m)==m)).items())))
        if key not in lut: lut[key]=len(kinds); kinds.append(key)
        typ.append(lut[key])
    n=len(kinds)
    return tuple((r,tuple((n-1-i,m) for i,m in row)) for r,row in reversed(kinds))

@cache
def sk(B,k):
    idx=lambda u,j:(u-1)*(k+1)+j
    def row(u,j):
        return tuple((idx(v,e),a*G(k-j,e-j) << ((B[v][0]-B[u][0])*(k-e)))
                     for v,a in ((u,1),)+B[u][1] if v
                     for e in range(j,k+1) if (v,e)!=(u,j))
    return (tuple((B[u][0]+j,row(u,j)) for u in range(1,len(B)) for j in range(k+1)),
            tuple(row(0,j) for j in range(k+1)))

@cache
def lift(B,k):
    N,E=sk(B,k)
    return ((0,tuple((i+1,m) for i,m in E[0])),)+tuple(
        (r,tuple((i+1,m) for i,m in row)) for r,row in N)

# Prop. 4.6-4.7: (F*)^{-1} H* = zeta^{rev,sgn}. Work in coefficient differences.
def accum(v,r,row,P,Y):
    for i,m in row:
        g=P[i][0]-r; w=m if g&1 else -m
        for j,c in enumerate(Y[i]):
            z=w*c; v[j]+=z; v[j+g+1]-=z

def start(d):
    v=[0]*(d+2); v[d]=(-1)**d
    return v

def finish(v,d):
    from itertools import accumulate
    p=list(accumulate(v))[:d+1]
    if d:
        assert p.pop()==0 and p==p[::-1] and p[0]>0
    return tuple(p)

@cache
def mixed(B,k):
    N,E=sk(B,k); R=B[-1][0]+k; Y=[None]*len(N)
    for i in reversed(range(len(N))):
        r,row=N[i]; v=start(R-r); accum(v,r,row,N,Y); Y[i]=finish(v,R-r)
    result=[]
    for j,row in enumerate(E):
        v=start(R-j); accum(v,j,row,N,Y); result.append(tuple(v))
    return result

def chow(B,k,D):
    E=mixed(B,k); R=B[-1][0]+k; Y=[None]*len(D)
    for i in reversed(range(len(D))):
        r,row=D[i]; v=list(E[r]); accum(v,r,row,D,Y); Y[i]=finish(v,R-r)
    return Y[0]

def gamma(h):
    d=len(h)-1; out=[]
    for i in range(d//2+1):
        out.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(out)))
    return tuple(out)

def half(h):
    if len(h)%2: return h
    q=[h[0]]
    for c in h[1:-1]: q.append(c-q[-1])
    assert q[-1]==h[-1]
    return q

def sv(h,s):
    a,b=s.numerator,s.denominator
    e=b.bit_length()-1; assert b==1<<e
    v=h[-1]
    for i,c in enumerate(reversed(h[:-1]),1): v=(c<<(i*e))-a*v
    return (v>0)-(v<0)

def signs(h,ss):
    out=[]
    for s in ss:
        v=sv(h,s)
        if v and (not out or out[-1][1]!=v): out.append((s,v))
    return out

def sep(h):
    p=half(h); n=(len(p)-1)//2
    for level in (3,6,9):
        L=1<<level
        grid=[Fraction(0)]+[Fraction(L+i,L<<(j+1)) for j in reversed(range(45))
                            for i in range(L)]+[Fraction(1)]
        out=signs(p,grid)
        if len(out)==n+1:
            import bisect
            inds=[bisect.bisect_left(grid,s) for s,v in out]
            mid=[grid[(i+j-1)//2] for i,j in zip(inds[1:],inds[2:]+[len(grid)])]
            return [Fraction(0)]+mid
    return None

def sturm(h):
    f=sp.Poly.from_list(h[::-1],sp.Symbol('x'),domain=sp.ZZ).primitive()[1].sqf_part()
    a,b=f,f.diff().primitive()[1]
    signs=[]
    while not a.is_zero:
        l=1 if a.LC()>0 else -1
        signs.append((l*(-1)**a.degree(),int(sp.sign(a.TC())),l))
        if b.is_zero: break
        s=-1 if b.LC()>0 or (a.degree()-b.degree()+1)%2==0 else 1
        a,b=b,s*a.prem(b).primitive()[1]
    def var(i):
        s=[t[i] for t in signs if t[i]]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return f.degree(),var(0)-var(1),var(1)-var(2)

def decs(k):
    yield ("empty",),pg(0)
    for h in range(1,k+1):
        for z in range(h):
            yield ("diff",h,z),pg(h) if not z else lift(pg(h-z),z)
    for a in range(1,k//2+1):
        for b in range(a,k-a+1): yield ("split",a,b),split(a,b)
    for t in range(k-7):
        for q in range(2): yield ("eval",q,t),seed(q) if not t else lift(seed(q),t)

t0=time.monotonic()
for m,k in [(12,4),(5,8),(5,12),(12,12),(13,12),(12,16),(24,12),(36,12)]:
    B=circ(m); h0=chow(B,k,pg(0)); ss=sep(h0)
    assert ss is not None
    n=(len(h0)-1)//2; count=common=0
    for label,D in decs(k):
        h=chow(B,k,D)
        if len(signs(half(h),ss))==n+1: common+=1
        elif sep(h) is None:
            c=sturm(h)
            if c!=(len(h)-1,len(h)-1,0):
                print("EXCEPTION",m,k,label,h,c,flush=True)
                raise SystemExit
        count+=1
        if (m,k)==(12,12) and label in [("eval",0,4),("eval",1,4)]:
            print("matched",m,k,label,"gamma first 3",gamma(h)[:3],"Sturm",sturm(h),flush=True)
    print("length, kernel, tested, certified by SAME separator, seconds",
          m,k,count,common,round(time.monotonic()-t0,2),flush=True)
    if (m,k)==(12,12): print("witnesses for s=-x:",*[str(s) for s in ss],flush=True)
```
