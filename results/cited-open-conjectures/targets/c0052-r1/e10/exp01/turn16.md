```python
from math import comb, factorial
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict

# Can the angular functions converge to their harmonic models uniformly
# over ALL compositions as N grows at fixed degree? Test an insertion
# invariant for that statement, not just for special final blocks.
#
# M=N+1; W_s is the total coefficient at combined y,z-degree s.
# In p=z+y, m=z-y, J_l is half the l1 norm of the interior Fourier
# coefficients of row l, scaled by 2^l. Thus J_l/W_l bounds its
# normalized deviation from the pure cos(l theta) or sin(l theta).
# Define Z=J_l + sum_{2<=s<l} (C*M)^((l-s)/2) W_s, over even s.
def B(n,k):
    return comb(n,k) if 0<=k<=n else 0

def D(t,r):
    return comb(t+r-1,r)

def constants(l):
    E=2*(1+2*l)**l
    C=(1<<(l+4))*l*E
    return E,C

def symbolic_bounds(l):
    E,C=constants(l)
    q=1+Q(1,8*l*l)
    lam=1-Q(1,l)
    # A same-degree transition is diagonal on p^(t-j)m^j, with
    # eigenvalue [u^r](1-u)^(-(t-j))(1+u)^(-j). Its ratio to D(t,r)
    # is the rth moment of 2X-1 for X~Beta(t-j,j).
    # At r=1 use the mean; at r>=2 bound by the second moment.
    assert 1-Q(2,l)<=lam
    assert Q((l-2)**2+l,l*(l+1))<=lam
    # A jump s -> t=s+2u, u>0, has total weight at most
    # E*(M+r)^u*D(t,r) per input monomial, for EVERY r. Indeed
    # V W-v w <= V W*(y/Y+z/Z) <= (2t/r)*V W, where
    # Y=(b+r+y)/2 and Z=(c+r+z)/2. Sum the bound
    # V W <= ((r+2t)/2)^t/(y! z!), then D(t,r)>=r^(t-1)/(t-1)!.
    #
    # For r<=M/(8l²), divide the new potential by D(l,r).
    # Relative to each old lower-level term: diagonal multiplier at
    # most q^(l/2)*(1-2/l); all jumps together cost at most
    # q^(l/2)*E*(1/(C-1)+2^(l-1)/C).
    # Geometric series gives q^(l/2)<=1/(1-1/(16l)).
    upper=(1-Q(2,l)+E*(Q(1,C-1)+Q(1<<(l-1),C)))/(1-Q(1,16*l))
    assert q**(l//2)<=1/(1-Q(1,16*l)) and upper<lam and q*lam<1

@lru_cache(16000)
def edges(a,b,c,r,l):
    out=[]
    S=b+c
    for u in range(min(r,(l-S)//2)+1):
        t=S+2*u; T=a+r-u
        U,uu=B(T,u),B(T-1,u-1)
        if not U: continue
        for y in range((b+r)%2,t+1,2):
            z=t-y; h=(b+r-y)//2; j=(c+r-z)//2
            if min(h,j)<0: continue
            Y=b+r-h; Z=c+r-j
            V,v=B(Y,h),B(Y-1,h-1); W,w=B(Z,j),B(Z-1,j-1)
            e=(U*V-uu*v)*W-(uu*V+U*v+2*uu*v)*w
            if e: out.append(((T-u,y,z),e))
    return out

def insert(F,r,l):
    G=defaultdict(int)
    for abc,w in F.items():
        for xyz,e in edges(*abc,r,l):
            G[xyz]+=w*e
    return G

@lru_cache(100)
def transform(l):
    return [[sum((-1)**i*B(y,i)*B(l-y,j-i) for i in range(j+1))
             for y in range(l+1)] for j in range(1,l)]

def potential(F,M,l):
    E,C=constants(l)
    row=[0]*(l+1)
    W=defaultdict(int)
    for (a,y,z),v in F.items():
        assert a+y+z==M
        W[y+z]+=v
        if y+z==l: row[y]+=v
    jj=sum(abs(sum(a*b for a,b in zip(row,f))) for f in transform(l))
    Z=Q(jj,2)+sum((C*M)**((l-s)//2)*W[s] for s in range(2,l,2))
    return W[l],Z

def check_small(l):
    E,C=constants(l)
    n=0
    # Test the contraction coefficientwise, including arbitrary
    # unsymmetric input monomials (even b+c and b,c of equal parity).
    for r in (1,2,3,7,30):
        M=8*l*l*r
        for s in range(2,l+1,2):
            for b in range(s+1):
                F={(M-s,b,s-b):1}
                G=insert(F,r,l)
                w,z=potential(F,M,l); W,Z=potential(G,M+r,l)
                assert Z*l<=(l-1)*D(l,r)*z
                assert W>=D(l,r)*w
                n+=1
    return n

def check_large(l):
    E,C=constants(l)
    # Large-block reset. At output degree t and input degree S, write
    # u=(t-S)/2, X=a+r, norm_t=r*(a*t+r*S). Up to relative error
    # delta<=4l(l+3)/r, the total mass produced equals
    # binom(X-u,u)/(X-u) * norm_t * r^(t-2)/t!.
    # This follows by the determinant identity and falling-factorial
    # bounds; verify it at the transition level below. In particular
    # W'_s/W'_l <= A/((M+r)^j*r^(2j)), j=(l-s)/2. Compare thinnings
    # of the SAME source before adding positive contributions; use
    # (M+r)/2 <= X-2u <= X <= M+r and norm_s<=norm_l.
    # J'_l/W'_l <= 2^l*delta/(1-delta), by linearity of the Fourier
    # transform and the parity-binomial model's zero interior modes.
    A=3*(1<<(l//2+1))*factorial(l//2)*factorial(l)
    n=0
    for r in (16*l*(l+3),16*l*(l+3)+1,37*l*l+11):
        delta=Q(4*l*(l+3),r)
        for S in range(2,l+1,2):
            for b in range(S//2+1):
                for a in (0,5,r*r+1):
                    M=a+S; G=insert({(a,b,S-b):1},r,l)
                    mass=defaultdict(int)
                    for (_,y,z),v in G.items():
                        t=y+z; u=(t-S)//2; X=a+r
                        den=(X-u)*factorial(y)*factorial(z)*(1<<(t-1))
                        num=B(X-u,u)*r*(a*t+r*S)*r**(t-2)
                        assert abs(v*den-num)<=delta*num
                        mass[t]+=v
                    assert mass[l]>0
                    W,Z=potential(G,M+r,l)
                    for s in range(S,l,2):
                        j=(l-s)//2
                        assert mass[s]*(M+r)**j*r**(2*j)<=A*mass[l]
                    bound=(1<<l)*delta/(1-delta)+A*sum(Q(C,r*r)**j for j in range(1,l//2))
                    assert Z<=W*bound
                    n+=1
    return n

def run():
    sm=lg=0
    for l in range(2,202,2): symbolic_bounds(l)
    for l in (2,4,6,8,10,12,16,20,24):
        sm+=check_small(l); lg+=check_large(l)
        print("combined degree",l,"cumulative small-block contraction / large-block reset tests",
              sm,lg,flush=True)
    # Consequence for arbitrary compositions: for fixed l, Z/W_l =
    # O_l(1/M), uniformly. For r<=M/(8l²), contraction by (1-1/l)
    # implies it preserves a bound K/M since (M+r)/M<=q<1/lambda.
    # Otherwise M+r<(8l²+1)r and the reset bound is O_l(1/r).
    # Bounded initial sizes need only a finite constant: W_l>=1 when
    # N>=l (root with l children; attach all remaining vertices as
    # children of its first child; label monotonically in preorder).
    # Thus for any fixed anchor degree both adjacent rows converge
    # uniformly to their harmonics at rate O_d(1/N). Bernstein gives
    # the same rate for their second derivatives at fixed d.
run()
```
