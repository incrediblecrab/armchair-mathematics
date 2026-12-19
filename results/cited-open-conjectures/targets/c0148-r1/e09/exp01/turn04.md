```python
from collections import Counter, defaultdict
from itertools import accumulate
from math import factorial, prod
import time
import numpy as np

def parts(n,w,h):
    if n == 0:
        yield ()
    elif h:
        for i in range(min(n,w),0,-1):
            for p in parts(n-i,i,h-1):
                yield (i,)+p

def comp(p,N,L):
    return tuple(y for y in (L-x for x in reversed(p+(0,)*(N-len(p)))) if y)

def contains(p,r):
    return len(p)>=len(r) and all(x>=y for x,y in zip(p,r))

def cells(p):
    return Counter((w-j-1,1+sum(v>j for v in p[i+1:]))
                   for i,w in enumerate(p) for j in range(w))

def dom(p,r):
    return all(x<=y for x,y in zip(accumulate(p),accumulate(r+(0,)*len(p))))

def degrees(c):
    return (sum(a*v for (a,b),v in c.items()),
            sum(b*v for (a,b),v in c.items()))

def source_generic(r,H):
    h=sum(r)
    H=min(H,h)
    c=cells(r)
    A,T=degrees(c)
    S=A+1
    bound=(1<<h)*factorial(h)*factorial(H)
    bits=(2*bound+1).bit_length()
    base=1<<bits
    powers=[[1<<(bits*(a+b*S)) for b in range(H+1)] for a in range(r[0]+1)]
    cr=prod((1-powers[a][b])**v for (a,b),v in c.items())
    r0=r+(0,)*(H-len(r))
    E=sum(powers[a][H-1-i] for i,a in enumerate(r0))
    mon={}
    result={}
    for p0 in parts(h,r[0],H):
        if not dom(p0,r):
            continue
        p=p0+(0,)*(H-len(p0))
        beta=[0]*H
        groups={}
        def visit(i,used,sign,ew):
            if i<0:
                v=tuple(sorted(beta,reverse=True))
                if v in mon:
                    z,w=groups.get(v,(0,0))
                    groups[v]=(z+sign,w+sign*ew)
                return
            x=p[i]+H-1-i
            lo=max(0,x-r[0])
            hi=min(H-1,x)
            free=((1<<(hi+1))-(1<<lo)) & ~used
            while free:
                bit=free & -free
                free-=bit
                j=bit.bit_length()-1
                beta[i]=x-j
                visit(i-1,used|bit,-sign if (used>>(j+1)).bit_count()%2 else sign,
                      ew+powers[x-j][j])
        if p==r0:
            val,off=cr,0
        else:
            visit(H-1,0,1,0)
            ep=sum(powers[a][H-1-i] for i,a in enumerate(p))
            val,rem=divmod(sum((w-z*E)*mon[v] for v,(z,w) in groups.items()),E-ep)
            assert rem==0,(r,p,"eigen-equation")
            off=sum(z*mon[v] for v,(z,w) in groups.items())
        mon[p]=val
        val+=off
        F=np.zeros((T+1,A+1),dtype=object)
        i=0
        while val:
            z=val&(base-1)
            if z>=base//2:
                z-=base
            if z:
                b,a=divmod(i,S)
                assert abs(z)<=bound and b<=T
                F[b,a]=z
            val=(val-z)>>bits
            i+=1
        result[p0]=F
    return result

def multiply(F,a,b):
    H,W=F.shape
    G=np.zeros((H+b,W+a),dtype=object)
    G[:H,:W]=F
    G[b:,a:]-=F
    return G

def divide(F,a,b):
    H,W=F.shape
    assert b>0 and H>b and W>a
    for j in range(b,H):
        F[j,a:]+=F[j-b,:W-a]
    assert not F[H-b:,:].any()
    assert not a or not F[:H-b,W-a:].any()
    return F[:H-b,:W-a].copy()

start=time.monotonic()
jobs=defaultdict(list)
for h in range(1,14):
    for r in parts(h,h,h):
        for N in range(len(r),2*len(r)):
            for L in range(r[0],2*r[0]):
                u=comp(r,N,L)
                if sum(u)>=14 and not contains(u,r) and not contains(r,u):
                    jobs[r].append((N,L,u))

assert len(jobs)==143 and sum(map(len,jobs.values()))==175
stats=Counter()
by_m=defaultdict(Counter)
net_resonance=Counter()
by_resonance=defaultdict(Counter)
primary=Counter()
max_l1=0
for r,rectangles in jobs.items():
    c=cells(r)
    sources=source_generic(r,max(N for N,L,u in rectangles))
    for N,L,u in rectangles:
        cu=cells(u)
        plus,minus=cu-c,c-cu
        n=sum(u)
        D,B=degrees(cu)
        resonant={a//b for a,b in minus if a and a%b==0}
        for m in resonant:
            order=sum(v for (a,b),v in plus.items() if a==m*b)
            order-=sum(v for (a,b),v in minus.items() if a==m*b)
            net_resonance[order]+=1
        for p,F0 in sources.items():
            if len(p)>N:
                continue
            lam=comp(p,N,L)
            F=F0.copy()
            for a,b in plus.elements():
                F=multiply(F,a,b)
            for a,b in minus.elements():
                F=divide(F,a,b)
            assert F.shape==(B+1,D+1)
            assert np.array_equal(F,(-1)**n*F[::-1,::-1])
            l1=int(np.abs(F).sum())
            max_l1=max(max_l1,l1)
            b,a=np.nonzero(F)
            dtype=np.int64 if l1<2**63 else object
            z=((-1)**n*F[b,a]).astype(dtype)
            tb=B-b
            stats["target-rectangle pairs"]+=1
            stats["generic nonzero terms"]+=len(z)
            for m in range(1,D+1):
                v=np.zeros(B*m+D+1,dtype=dtype)
                np.add.at(v,a+tb*m,z)
                v=v.tolist()
                for _ in range(n):
                    v=list(accumulate(v))
                    assert v.pop()==0,(u,lam,m,"nonexact normalization")
                assert v==v[::-1],(u,lam,m,"reciprocity")
                if min(v)<0:
                    d=next(i for i,x in enumerate(v) if x<0)
                    print("CANDIDATE source,N,L,mu,lambda,m,d,coefficient:",
                          r,N,L,u,lam,m,d,v[d],flush=True)
                    raise SystemExit
                zeros=v.count(0)
                nz=len(v)-zeros
                stats["target-m triples"]+=1
                stats["positive scalars"]+=nz
                stats["zero scalars"]+=zeros
                stats["zero polynomials"]+=not nz
                if nz:
                    first=next(i for i,x in enumerate(v) if x)
                    stats["internal zero scalars"]+=zeros-2*first
                    stats["nonunit nonzero leading coefficients"]+=v[first]!=1
                if m<=3:
                    by_m[m]["surviving" if nz else "zero"]+=1
                if m in resonant:
                    by_resonance[m]["surviving" if nz else "zero"]+=1
                if (r,N,L)==((4,4,4),5,7):
                    primary["positive"]+=nz
                    primary["zero"]+=zeros
                    primary["zero polynomials"]+=not nz
        stats["rectangles"]+=1
        if stats["rectangles"]%25==0:
            print("rectangles, triples, elapsed:",stats["rectangles"],
                  stats["target-m triples"],round(time.monotonic()-start,1),flush=True)

assert stats["target-m triples"]==55295
assert stats["positive scalars"]+stats["zero scalars"]==88448970
assert primary=={"positive":796054,"zero":51617,"zero polynomials":23}
print("full sweep:",dict(stats))
print("m<=3:",{m:dict(v) for m,v in by_m.items()})
print("raw-denominator resonances by net order:",dict(net_resonance))
print("raw-denominator resonant targets:",{m:dict(v) for m,v in by_resonance.items()})
print("primary rectangle:",dict(primary))
print("max generic coefficient l1 norm:",max_l1)
print("elapsed:",round(time.monotonic()-start,1))
```
