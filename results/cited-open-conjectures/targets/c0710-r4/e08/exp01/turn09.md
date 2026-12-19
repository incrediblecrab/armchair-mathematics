```python
from fractions import Fraction as F
from functools import lru_cache
from math import lcm, prod
from time import monotonic
from sympy import factorint, primerange
import numpy as np

# Strengthen the same anchored slope test: require only SEVEN possible
# hits, not thirteen. Also translate the coefficient exclusions into
# bounds on the actual reduced parameter denominator v and endpoint height.
STEPS = [2,2,3,2,3,5,7,2,11,13,5,17,19,3,23,7,29,31,2,37,41,43,47]
TARGET = prod(STEPS)
assert TARGET == 3099044504245996706400
FULL = (1 << 55) - 1
start = monotonic()

def add(P,Q,A,B,p=None):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    z,w = Q
    if x == z:
        if (y+w == 0 if p is None else (y+w)%p == 0): return None
        a,b = 3*x*x+2*(B-A)*x-A*B,2*y
    else:
        a,b = w-y,z-x
    t = a/b if p is None else a*pow(b,-1,p)%p
    h = t*t-(B-A)-x-z
    k = t*(x-h)-y
    return (h,k) if p is None else (h%p,k%p)

def mul(n,P,A,B,p):
    Q = None
    while n:
        if n&1: Q = add(Q,P,A,B,p)
        n //= 2
        if n: P = add(P,P,A,B,p)
    return Q

@lru_cache(None)
def factors(n):
    return tuple(map(int,factorint(n)))

def local_data(A,B,basis):
    rows = []
    for p in map(int,primerange(5,16001)):
        if 2*A*B*(A+B)*17*53 % p == 0: continue
        x = np.arange(p,dtype=np.int64)
        leg = np.full(p,-1,dtype=np.int8)
        leg[x*x%p] = 1
        leg[0] = 0
        order = p+1+int(leg[x*(x-A)*(x+B)%p].sum())
        dirs = []
        for X,Y in basis:
            R = tuple(z.numerator*pow(z.denominator,-1,p)%p for z in (X,Y))
            D = add(R,R,A,B,p)
            n = order
            for f in factors(order):
                while n%f==0 and mul(n//f,D,A,B,p) is None: n //= f
            dirs.append((D,n))
        period = lcm(*(n for D,n in dirs))
        if TARGET%period == 0: rows.append((period,p,dirs))
    return rows

def sieve(C,row,A,B,d,e):
    period,p,dirs = row
    c = 54*d
    def orbit(D,n):
        out = [None]
        for _ in range(1,n): out.append(add(out[-1],D,A,B,p))
        assert add(out[-1],D,A,B,p) is None
        return out
    U = [add((c%p,c*e%p),P,A,B,p) for P in orbit(*dirs[0])]
    V = orbit(*dirs[1]) if len(dirs)==2 else [None]
    inv = pow(c*e,-1,p)
    sq = {j*j%p for j in range((p+1)//2)}
    # Deliberately allow every index at a pole (weaker than turn 7).
    masks = {None:FULL,c%p:FULL}
    anchors = sum(1<<i for i in (0,d,e,54))
    out = []
    for m,n,z in C:
        P = add(U[m%len(U)],V[n%len(V)],A,B,p)
        x = None if P is None else P[0]
        if x not in masks:
            s = (x-c)*inv%p
            h = sum(1<<i for i in range(55) if (1+i*s)%p in sq)
            assert h&anchors == anchors
            masks[x] = h
        w = z & masks[x]
        if w.bit_count() >= 7: out.append((m,n,w))
    return out

# lambda is the base-2 canonical height in the x-height convention of turn 6.
# Complete the square in each variable to bound lambda(mR1+nR2) from
# below by gamma*max(m^2,n^2), using only certified rational endpoints.
a0,b0 = F(1169,192),F(139,96)
cross = max(abs(F(31903,3072)-F(14615,3072)),
            abs(F(14689,3072)-F(31829,3072)))/4
gamma2 = min(a0-cross**2/b0,b0-cross**2/a0)
assert gamma2 > F(11,10)

def height_bound(A,B,d,e,M,classes,eps,threshold):
    rank = 1 if A==1 else 2
    gamma = F(24667,1536) if rank==1 else gamma2
    def centered_abs(x):
        t = x%(2*M)
        return min(t,2*M-t)
    bounds = []
    for m,n in classes:
        u = centered_abs(2*m)
        v = centered_abs(2*n+eps) if rank==2 else 0
        if rank==1 and u==0:
            # m=0 yields +/-P0, hence s=0. The next coefficient is 2M.
            bounds.append(2*M)
        elif rank==2 and u==0 and v==1:
            # Free part +/-R2 and the same 2-torsion part gives +/-P0.
            bounds.append(2*M-1)
        else:
            bounds.append(max(u,v))
    L = min(bounds)
    Cdup = max((1+A*B)**2,4*(1+A)*(1+B))
    # s=h/b reduced, H*=b+54h=y^2/gcd(a,q). The reduced x-coordinate
    # height of c(1+es) is <=c H*, and lambda <= log2 H(x)+log2(Cdup)/3.
    lower = gamma*L**2 - (54*d).bit_length() - F(Cdup.bit_length(),3)
    K = lower.numerator//lower.denominator
    # In the u/v model, Y/v^2=108t-54t^2-d increases up to
    # 2sqrt(54d)-2d <17, so H* <= Y^2 < 2^9 v^4.
    assert 4*54*d < (17+2*d)**2
    J = (K-9)//4
    print("anchors",(d,e),"hit threshold",threshold,"period",M,
          "minimum free coefficient norm >=",L,
          "H*=y^2/gcd(a,q) > 2^K, K =",K,
          "reduced slope denominator v > 2^J, J =",J,flush=True)
    return K,J

for A,B,basis,families in [
    (1,2808,[(F(69277,1156),F(125082945,39304))],[(1,53)]),
    (2,2754,[(F(-16),F(888)),(F(-51),F(2703))],[(1,52),(2,53)])
]:
    rows = local_data(A,B,basis)
    rank = len(basis)
    for d,e in families:
        c = 54*d
        P0 = F(c),F(c*e)
        eps = 0
        if rank==1:
            assert add(P0,P0,A,B)==(F(1),F(0))
            known = [(0,0)]
        else:
            for k in (-1,1):
                T = add(P0,(basis[1][0],-k*basis[1][1]),A,B)
                if T is None or T[1]==0:
                    eps = k
                    break
            assert eps != 0
            # P0=eps*R2+T, with 2T=0. The two constant representatives
            # have (m,n)=(0,0),(0,-eps), agreeing with turn 7.
            known = [(0,0),(0,-eps)]
            assert set(known)=={(0,0),(0,1 if d==1 else -1)}
        K,J = height_bound(A,B,d,e,TARGET,known,eps,13)
        assert K>4*10**43 and J>10**43

        stop = min(start+280,monotonic()+80)
        M,C,used = 1,[(0,0,FULL)],0
        for f in [1]+STEPS:
            H = M*f
            batch = sorted((r for r in rows if H%r[0]==0 and
                            (f==1 or M%r[0]!=0)),key=lambda r:-r[0])
            if len(C)*f**rank>450000 or monotonic()>stop: break
            D = [(m+i*M,n+j*M,z) for m,n,z in C for i in range(f)
                 for j in range(f if rank==2 else 1)]
            for row in batch:
                D = sieve(D,row,A,B,d,e)
            C,M,used = D,H,used+len(batch)
        assert {(m%M,n%M) for m,n in known} <= {(m,n) for m,n,w in C}
        print("seven-hit sieve: anchors",(d,e),"reached target",M==TARGET,
              "period",M,"good primes",used,"remaining classes",len(C),
              flush=True)
        if len(C)<=15:
            print("centered classes and possible hit counts:",
                  sorted((m if 2*m<=M else m-M,n if 2*n<=M else n-M,
                          w.bit_count()) for m,n,w in C),flush=True)
        height_bound(A,B,d,e,M,[(m,n) for m,n,w in C],eps,7)
```
