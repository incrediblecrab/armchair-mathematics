```python
from functools import cache
from fractions import Fraction as F
from math import comb, factorial, cos, pi
import time

# Packed exact polynomial arithmetic in q. At the end, recover the
# integer coefficients (not merely the values at a large field size).
RMAX=40
DENS=16384
dmax=(RMAX-1)//2
max_num=2*DENS*RMAX**2
width=(factorial(RMAX).bit_length()+RMAX+12+
       dmax*max_num.bit_length())
Q=1<<width
mask=Q-1
half=Q//2

@cache
def gb(n,k):
    if k==0 or k==n: return 1
    return gb(n-1,k-1)+(gb(n-1,k)<<(width*k))

@cache
def hpg(n):
    if not n: return (1,)
    # Theorem 4.1: group by penultimate flat of dimension j.
    # A difference array multiplies H_j by x+...+x^(n-j-1).
    diff=[0]*(n+1)
    for j in range(n-1):
        a=gb(n,j)<<(width*comb(n-j,2))
        for i,b in enumerate(hpg(j)):
            z=a*b
            diff[i+1]+=z
            diff[i+n-j]-=z
    h=[]; a=0
    for z in diff[:-1]:
        a+=z; h.append(a)
    h[0]+=1<<(width*comb(n,2))
    assert h==h[::-1]
    return tuple(h)

@cache
def G(n):
    g=[]
    for i in range((n-1)//2+1):
        g.append(hpg(n)[i]-sum(a*comb(n-1-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g)

def hull(r):
    N=Q*(Q+1)
    sigs=[(Q*(Q-j),N if j==0 else 0,N if j<=1 else 0,0,0)
          for j in (0,1,2,Q)]
    sigs.extend([(Q**2,N,N,-1,2),(Q**2-1,Q**2-1,N,0,1)])
    sigs.extend((Q**2-p,Q-1+Q*(Q-p),N-1,0,1-p) for p in (2,Q))
    D=(Q-1)**(r-3)
    hs=[]
    for m,e,b,c,d in sigs:
        a=list(G(r))
        for k,l,z in ((r-1,-Q-1-D*m,0),(r-2,1+D*e,-1-D*b),(r-3,D*c,D*d)):
            for i,v in enumerate(G(k)):
                a[i]+=v*l
                if z: a[i+1]+=v*z
        hs.append(a)
    return hs

def unpack(z):
    a=[]
    while z:
        v=z&mask
        if v>=half: v-=Q
        a.append(v)
        z=(z-v)>>width
    return a[::-1]

# Each G_k has nonnegative q-coefficients (permutations weighted by
# inversions at fixed descent set), and G_k(1,1)<=k!. Multiplying
# by the eight vertex multipliers increases total coefficient l1
# norm by at most 2^(r+10). Clearing the separator denominator adds
# at most max(num,den)^d. Thus all unpacked digits are unambiguous.
def signpoly(h,s,i):
    d=len(h)-1
    if i==0: z=h[0]
    elif i==d: z=h[-1]
    else:
        n,b=s.numerator,s.denominator
        assert max(n,b)<max_num
        z=h[-1]; e=1
        for a in h[-2::-1]:
            e*=b
            z=a*e-((z*n)<<width)
        if i%2: z=-z
    p=unpack(z)
    assert p and p[0]>0
    return p

def cutoff(rows):
    # If all Horner prefixes at K are positive, induction gives
    # positivity at EVERY real q>=K, including between field sizes.
    def ok(K):
        for row in rows:
            a=0
            for b in row:
                a=K*a+b
                if a<=0: return False
        return True
    hi=2
    while not ok(hi): hi*=2
    lo=1
    while hi-lo>1:
        m=(hi+lo)//2
        if ok(m): hi=m
        else: lo=m
    return hi

start=time.monotonic()
for r in range(5,RMAX+1):
    hs=hull(r); d=(r-1)//2
    # Zeros of T_(r-2) separate T_(r-1) and z T_(r-3);
    # trig values propose rationals, never certify their signs.
    seps=[F(round(DENS/(4*cos(pi*j/(r-1))**2)),DENS) for j in range(1,d)]
    rows=[signpoly(h,s,i) for i,s in enumerate([None]+seps+[None]) for h in hs]
    K=cutoff(rows)
    print("r",r,"exact all-q tail",K,"sign polynomials",len(rows),
          "max degree",max(map(len,rows))-1,"elapsed",round(time.monotonic()-start,1),
          flush=True)
    if time.monotonic()-start>210: break
```
