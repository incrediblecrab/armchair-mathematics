```python
from math import lcm
from functools import lru_cache
from sympy import primerange, factorint
import numpy as np

# Instead of scanning a larger coefficient box, sieve ALL coefficient
# residues modulo a growing period. Keep the same 13 indices possible
# at every prime. The result is a necessary condition at arbitrary height.
FULL = (1 << 55) - 1
STEPS = [2,2,3,2,3,5,7,2,11,13,5,17,19,3,23,7,29,31,2,37,41,43,47]
PMAX = 16000
CAP = 350000

def add(P,Q,A,B,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    z,w=Q
    if x==z:
        if (y+w)%p==0: return None
        h=(3*x*x+2*(B-A)*x-A*B)*pow(2*y,-1,p)%p
    else:
        h=(w-y)*pow(z-x,-1,p)%p
    v=(h*h-(B-A)-x-z)%p
    return v,(h*(x-v)-y)%p

def mul(n,P,A,B,p):
    Q=None
    while n:
        if n&1: Q=add(P,Q,A,B,p)
        n//=2
        if n: P=add(P,P,A,B,p)
    return Q

@lru_cache(None)
def prime_divs(n):
    return tuple(map(int,factorint(n)))

def curve_data(A,B,basis):
    rows=[]
    for p in map(int,primerange(5,PMAX+1)):
        if 2*A*B*(A+B)*17*53 % p==0: continue
        x=np.arange(p,dtype=np.int64)
        leg=np.full(p,-1,dtype=np.int8)
        leg[(x*x)%p]=1
        leg[0]=0
        order=p+1+int(leg[(x*(x-A)*(x+B))%p].sum())
        dirs=[]
        for xn,xd,yn,yd in basis:
            R=(xn*pow(xd,-1,p)%p,yn*pow(yd,-1,p)%p)
            D=add(R,R,A,B,p)
            n=order
            for ell in prime_divs(order):
                while n%ell==0 and mul(n//ell,D,A,B,p) is None:
                    n//=ell
            dirs.append((D,n))
        rows.append((lcm(*(n for D,n in dirs)),p,dirs))
    return rows

def multiples(D,n,A,B,p):
    vals=[None]
    for _ in range(1,n): vals.append(add(vals[-1],D,A,B,p))
    assert add(vals[-1],D,A,B,p) is None
    return vals

def filter_prime(candidates,row,A,B,d,e):
    _,p,dirs=row
    c=54*d
    assert (c*e)%p
    O=(c%p,c*e%p)
    U=multiples(*dirs[0],A,B,p)
    U=[add(O,P,A,B,p) for P in U]
    V=multiples(*dirs[1],A,B,p) if len(dirs)==2 else [None]
    inv=pow(c*e,-1,p)
    sq={i*i%p for i in range((p+1)//2)}
    # At a pole x has negative even valuation and square leading unit
    # (use y^2=x(x-A)(x+B)). For p not dividing i, the squareclass
    # of 1+i*s is then the squareclass of i/(ce). Leave p|i unrestricted.
    pole=sum(1<<i for i in range(55) if i%p==0 or i*inv%p in sq)
    anchors=sum(1<<i for i in (0,d,e,54))
    masks={None:pole,c%p:FULL}
    kept=[]
    for m,n,z in candidates:
        P=add(U[m%len(U)],V[n%len(V)],A,B,p)
        x=None if P is None else P[0]
        if x not in masks:
            s=(x-c)*inv%p
            masks[x]=sum(1<<i for i in range(55) if (1+i*s)%p in sq)
        h=masks[x]
        assert h&anchors==anchors
        w=z&h
        if w.bit_count()>=13: kept.append((m,n,w))
    return kept

for A,B,basis,families in [
    (1,2808,[(69277,1156,125082945,39304)],[(1,53)]),
    (2,2754,[(-16,1,888,1),(-51,1,2703,1)],[(1,52),(2,53)])
]:
    rank=len(basis)
    data=curve_data(A,B,basis)
    for d,e in families:
        # All anchored points are P0+2E(Q) by the full 2-descent map.
        # Rank 2 has no doubled torsion. In rank 1 the other shift
        # P0+2P0=-P0 yields the same x-coordinates after m -> -m.
        C=[(0,0,FULL)]
        M=1
        used=0
        for f in [1]+STEPS:
            H=M*f
            batch=sorted((r for r in data if H%r[0]==0 and
                          (f==1 or M%r[0]!=0)),key=lambda r:-r[0])
            if len(C)*f**rank>CAP:
                print("lift cap before factor",f,"current period",M,flush=True)
                break
            C=[(m+i*M,n+j*M,z) for m,n,z in C for i in range(f)
               for j in range(f if rank==2 else 1)]
            for r in batch:
                C=filter_prime(C,r,A,B,d,e)
            used+=len(batch)
            M=H
            if M in (72,2520) or f>=11:
                print("anchors",(d,e),"period",M,"primes used",used,
                      "surviving coefficient classes",len(C),flush=True)
        def center(i):
            return i if 2*i<=M else i-M
        central=[]
        outside=[]
        for m,n,w in C:
            a,b=center(m),center(n)
            v=max(abs(a),abs(b))
            if v<=4:
                central.append((a,b,w.bit_count()))
                outside.append(M-v)
            else:
                outside.append(v)
        print("FINAL anchors",(d,e),"rank",rank,"M",M,"used",used,
              "classes",len(C),"out of",M**rank,
              "central (m,n,possible hit count)",sorted(central),
              "minimum possible coefficient sup norm outside radius 4",
              min(outside),flush=True)
        if len(C)<=18:
            print("all centered residue vectors:",
                  sorted((center(m),center(n),w.bit_count()) for m,n,w in C),
                  flush=True)
```
