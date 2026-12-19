```python
from math import gcd, isqrt
from bisect import bisect_left
import numpy as np

# Finite abstraction for all lengths, with two boundary conditions:
# CLOSED = true endpoints and at least one enlarged interior bag;
# OPEN = both endpoint degrees may be arbitrarily large, and only edges
# inside the interval count. OPEN will pay for low-width runs between peaks.
W, S, INF = 4096, 1 << 28, 1 << 57

def bins(top):
    ans = []
    lo = 1
    while lo <= top:
        hi = min(top, lo if lo <= 12 else (3*lo)//2)
        ans.append((lo, hi))
        lo = hi + 1
    return ans

A, M, DB = bins(W), bins(W*W), bins(3*W)
dh = [v for u,v in DB]
mh = [v for u,v in M]
na,nm,nd = len(A),len(M),len(DB)+1  # last degree index denotes infinity
N = na*nm*nd

def ix(a,m,d):
    return (a*nm+m)*nd+d

E = np.zeros((nm,nd,nd),dtype=np.int64)
for j,(lo,hi) in enumerate(M):
    p = (S*lo)**2
    for i,e in enumerate(dh):
        E[j,i,:-1] = [isqrt(p//(e*d)) for d in dh]

possible = {}
incident = [set() for _ in A]
for a,(al,ah) in enumerate(A):
    for b,(bl,bh) in enumerate(A):
        if al==ah and bl==bh:
            g=gcd(al,bl)
            js={bisect_left(mh,al*bl*q//g) for q in range(1,g+1)}
        else:
            js={j for j,(ml,mu) in enumerate(M) if mu>=max(al,bl) and ml<=ah*bh}
        possible[a,b]=sorted(js)
        incident[a].update(js)

# Once (a, outgoing mass bin, degree upper bound) is known, choose b.
# Relaxing consistency inside bins can only LOWER the minimum.
V=np.full((3,na,nm,nd), INF, dtype=np.int64)
src,dst,wide,local=[],[],[],[]
close=np.full((na,nm,nd),INF,dtype=np.int64)
for a,(al,ah) in enumerate(A):
    ks=[(0,0)]+[(lo,min(hi,ah-1)) for lo,hi in A if lo<ah
                 and not (al==ah and lo==hi and al*lo%2)]
    for j in incident[a]:
        s=min(W,M[j][1]//al)
        for kl,kh in ks:
            d=bisect_left(dh,min(3*W,kh+s))
            val=S*al*kl//(2*dh[d])-S//2
            close[a,j,d]=min(close[a,j,d],val)
            for b in range(na):
                if j in possible[a,b]:
                    V[0,b,j,d]=min(V[0,b,j,d],val)
        for b in range(na):
            if j in possible[a,b]:
                V[2,b,j,-1]=-S//2
        for t in incident[a]:
            inc=min(W,M[t][1]//al)
            bydegree={}
            for kl,kh in ks:
                d=bisect_left(dh,min(3*W,kh+s+inc))
                val=S*al*kl//(2*dh[d])-S//2
                bydegree[d]=min(bydegree.get(d,INF),val)
            for d,val in bydegree.items():
                src.append(ix(a,t,d))
                dst.append(ix(a,j,d))
                wide.append(int(al>1))
                local.append(val)
X,Y,F,C=[np.array(z,dtype=np.int64) for z in (src,dst,wide,local)]
del src,dst,wide,local
targets=[F*N+Y,N+Y,2*N+Y]

def pay():
    return (V[...,None]+E[None,None,:,:,:]).min(axis=-2)

print("width cutoff",W,"bins",na,nm,nd,"local transitions",len(X),flush=True)
for it in range(1,81):
    P=pay()
    T=np.full_like(V,INF)
    for f in range(3):
        v=P[f].ravel()[X]
        np.minimum.at(T.ravel(),targets[f],np.where(v<INF,v+C,INF))
    nxt=V.copy()
    for (a,b),js in possible.items():
        nxt[:,b,js,:]=np.minimum(nxt[:,b,js,:],T[:,a,js,:])
    if np.array_equal(nxt,V):
        valid=(P[1]<INF)&(close<INF)
        closed=int((P[1][valid]+close[valid]).min())
        op=min(-S//2,int(V[2].min())-S//2)
        print("Bellman fixed point after",it,"rounds")
        print("CLOSED: lower bound on R - L/2:",closed,"/",S)
        print("OPEN: lower bound on internal R - L/2:",op,"/",S)

        # H = {i : a_i>W}, h=|H|. Give each high bag half the weight of
        # each incident edge per endpoint. Its share is at least
        # a_i/(2 sqrt(3 M_i)), M_i=max width at distance <=2 from i.
        # With x_i=sqrt(a_i/W), y_i=sqrt(M_i/W), sum y<=5 sum x-4h:
        # each y_i-1 is a maximum of nearby nonnegative excesses,
        # each of which is used at most five times.
        # Cauchy then gives sum x_i^2/y_i >= (16/25)h since
        # u^2/(5u-4)>=16/25. There are at most 2h low-width runs.
        # Thus a strictly positive all-width gap follows if
        # (8/25)*sqrt(W/3) > 1/2 - 2*op/S.
        rhs=S//2-2*op
        print("large-width domination check (integer comparison):",
              64*W*S*S > 3*625*rhs*rhs)
        break
    V=nxt
else:
    print("No fixed point; no all-length claim.")
```
