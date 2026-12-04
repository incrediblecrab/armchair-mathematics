```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb
from random import Random

# K = gamma + delta - n is the defect from the face on which the
# previous same-side r-pair obstruction occurred. It need not bound gamma.
# Use the common w+ev binomial rather than either piecewise D-resolution.
@lru_cache(maxsize=40000)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def entries(P,i,load):
    A,m,n,B,c,F=P
    alpha,beta,g,delta,eps=load
    N=m+n
    K=g+delta-n
    V=beta-(N-i)
    E=eps-(N-i)
    G=A+B+F
    bands=defaultdict(int)
    # p exceptional 35's, x,y,z nonconstant (s,t) choices of 17,37,18.
    # h counts s choices including p; j counts the marked 35/37 slots;
    # k counts these slots NOT contributing u. zt counts t's from 18.
    for p in range(min(m,K)+1):
        for x in range(min(B,K-p)+1):
            for y in range(min(c,K-p-x)+1):
                z=K-p-x-y
                if z>F: continue
                j=y+p
                ways=C(m,p)*C(B,x)*C(c,y)*C(F,z)
                for zt in range(z+1):
                    for st in range(x+y+1):
                        h=p+z-zt+st
                        q=g-h
                        common=ways*C(z,zt)*C(x+y,st)*C(n,q)
                        if not common: continue
                        for k in range(j+1):
                            wt=common*C(j,k)*C(A,alpha-K+k)
                            if not wt: continue
                            # Each (bottom, complement) pair becomes
                            # (bottom+o, complement-o) at offset o.
                            cells=(i-g+h,N-i-p,V-c+j,G-alpha-V+c-k,
                                   E,B+c+g-K+zt-E)
                            bands[cells]+=wt
    row=[0,0,0]
    active={}
    for cells,wt in bands.items():
        b,d,f,h,a,z=cells
        tr=tuple(C(b+d,b+o)*C(f+h,f+o)*C(a+z,a+o) for o in (-1,0,1))
        if any(tr):
            active[cells]=tr
            for j in range(3): row[j]+=tr[j]*wt
    return tuple(row),active

def tcenter(P,i,load):
    shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
            (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
    I,U,V,S,T,E=[j+sum(x*h[k] for x,h in zip(P,shifts))
                  for k,j in enumerate((i,*load))]
    return U,I+V,-U-V+T,S,E-S-T,T

P=(1,3,4,1,2,1)
for i,load,expected in [(2,(1,8,1,4,7),(670,2304,620)),
                        (3,(0,7,2,2,5),(6,450,1800)),
                        (3,(1,7,2,3,6),(2646,9600,3080)),
                        (5,(1,5,3,2,5),(14600,13440,1170))]:
    tr,_=entries(P,i,load)
    assert tr==expected,(i,load,tr)
    print("Ptolemy control",i,load,tr)
P=(2,100,101,4,1,5)
i,load=101,(2,106,9,92,106)
(L,M,R),bands=entries(P,i,load)
assert len(bands)==1 and Fraction(M*M,L*R)==Fraction(591759,294400)
print("prior r-pair obstruction collapses to ONE binomial product:",list(bands),
      "T center",tcenter(P,i,load),"full ratio",Fraction(M*M,L*R),flush=True)

def envelope(lo,hi):
    # For every active conditional band let rho=R/M and ell=L/M.
    # rho*ell<=Q, max(rho)/min(rho)<=D. Kantorovich gives
    # (sum L)(sum R)/(sum M)^2 <= Q*(D+1)^2/(4D).
    Q=D=Fraction(1)
    for k in range(0,6,2):
        Q*=Fraction(hi[k]*hi[k+1],(hi[k]+1)*(hi[k+1]+1))
        D*=Fraction(hi[k+1]*(hi[k]+1),lo[k+1]*(lo[k]+1))
    return Q*(D+1)**2/(4*D)

def mixture_test(bands):
    # Could arbitrary nonnegative weights for these binomial bands fail?
    # A two-band obstruction is exact: the determinant on weights (1,t)
    # is a quadratic; test its minimum on t>=0 without a square root.
    items=list(bands.items())
    for j,(b,(L,M,R)) in enumerate(items):
        d=M*M-L*R
        for c,(l,m,r) in items[:j]:
            cross=L*r+l*R-2*M*m
            if cross>0 and cross*cross>4*d*(m*m-l*r):
                return b,c
    return None

rng=Random(3107007)
for K,draws in ((0,1300),(1,1800),(2,3500),(3,1600),(5,1000),(8,280)):
    cnt=Counter()
    first=None
    best=None
    for rep in range(draws):
        large=rep%12==0
        scale=4*max(1,K)**2 if large else 1
        A,m,n,B,c,F=P=tuple(rng.randint(2*scale,5*scale+12) for _ in range(6))
        G=A+B+F
        N=m+n
        def choose(lo,hi):
            if rep%4==1: return rng.choice((lo,min(lo+1,hi),max(lo,hi-1),hi))
            return rng.randint(lo,hi)
        g=choose(0,n+K)
        i=choose(max(1,g-K-1),N-1)
        alpha=choose(0,min(A+K,G))
        V=choose(c-K-1,c+G-alpha+1)
        E=choose(0,B+c+g)
        load=(alpha,V+N-i,g,n+K-g,E+N-i)
        (L,M,R),bands=entries(P,i,load)
        if not L*R: continue
        cnt["positive-endpoint triples"]+=1
        if M*M<L*R:
            print("FULL REVERSAL",P,"i",i,"load",load,"T center",tcenter(P,i,load),
                  "triple",(L,M,R),flush=True)
            raise SystemExit
        if best is None or M*M*best[1]<best[0]*L*R:
            best=(M*M,L*R,P,i,load,(L,M,R))
        lo=(i-g,N-i-K,V-c,G-alpha-V+c-K,E,B+c+g-K-E)
        hi=(i-g+K,N-i,V-c+K,G-alpha-V+c,E,B+c+g-E)
        if min(lo)>0:
            bound=envelope(lo,hi)
            assert L*R*bound.denominator<=M*M*bound.numerator
            if bound<=1: cnt["interval-certified"]+=1
            if min(lo)>=max(1,4*K*K):
                assert bound<1
                cnt["uniform 4K^2 interior"]+=1
        if K<=1:
            # Even boundary terms with zero centers are included.
            for l,m,r in bands.values():
                for ll,mm,rr in bands.values(): assert m*mm>=l*rr
        elif first is None and len(bands)<=110:
            obstruction=mixture_test(bands)
            if obstruction:
                first=(P,i,load,obstruction,Fraction(M*M,L*R))
    print("defect",K,dict(cnt),"least full ratio",
          (Fraction(best[0],best[1]),best[2:5]) if best else None,
          "first two-band obstruction (NOT a row failure)",first,flush=True)
```
