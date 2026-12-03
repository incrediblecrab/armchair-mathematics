```python
from math import comb, factorial, gcd, sin, cos, pi
from functools import lru_cache
from collections import defaultdict
import sympy as sp

# An insertion bound with NO cap on the anchor degree or prefix size.
# For anchor degree d and output parity beta, put L=2*(d+1+beta).
# Sufficient last-block size: r >= 128*L^2*(L+3)*2^(L/2).
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def check_identity():
    a,r,b,c,y,z=sp.symbols('a r b c y z')
    ell=y+z; S=b+c; u=(ell-S)/2
    ny=(r+b+y)/2; nz=(r+c+z)/2
    vy=ny-y; wz=nz-z
    # Cancel the SUBTRACTION in the Lagrange determinant before estimating.
    R=(a+r-u)*(ny*nz-vy*wz)-u*(vy*nz+ny*wz+2*vy*wz)
    twiceR=r*(a*ell+r*S)+(a+r)*(c*y+b*z)-(ell-S)*(r*S+b*c)
    assert sp.expand(2*R-twiceR)==0
    print("determinant identity verified symbolically",flush=True)

def prefix_insert(F,r):
    G=defaultdict(int)
    for (a,b,c),weight in F.items():
        for u in range(r+1):
            for j in range(r-u+1):
                k=r-u-j
                A,Y,Z=a+r-u,b+r-j,c+r-k
                U,V,W=B(A,u),B(Y,j),B(Z,k)
                if not U*V*W: continue
                uu,v,w=B(A-1,u-1),B(Y-1,j-1),B(Z-1,k-1)
                e=(U*V-uu*v)*W-(uu*V+U*v+2*uu*v)*w
                if e: G[A-u,Y-j,Z-k]+=weight*e
    return G

@lru_cache(None)
def prefix(parts):
    return prefix_insert(prefix(parts[:-1]),parts[-1]) if parts else {(1,0,0):1}

def row(parts,r,beta,d):
    ell=2*(d+beta); out=[0]*(d+1); types=0
    for (a,b,c),weight in prefix(parts).items():
        S=b+c
        if S>ell: continue
        u=(ell-S)//2
        assert S+2*u==ell and (b+r)%2==beta
        T=a+r-u
        U=comb(T,u)
        norm=r*(a*ell+r*S)
        assert norm>0
        types+=1
        for j in range(d+1):
            y=2*j+beta; z=ell-y
            ny,nz=(r+b+y)//2,(r+c+z)//2
            V,W=comb(ny,y),comb(nz,z)
            twiceR=norm+(a+r)*(c*y+b*z)-(ell-S)*(r*S+b*c)
            den=2*ny*nz
            E,remainder=divmod(twiceR*V*W,den)
            assert not remainder and E>0
            e,remainder=divmod(U*E,T)
            assert not remainder
            out[j]+=weight*e
            # E = [norm*(r/2)^(ell-2)/(2*y!*z!)] * (1+error).
            # Uniform bound, independent even of the input exponent a:
            # 2R/norm in [1-2ell/r, 1/(1-2ell/r)] by the identity.
            # V/ny and W/nz contribute at most ell+2 factors in the
            # same range after normalizing falling factorials by r/2.
            # Bernoulli gives |error| <= 4ell(ell+3)/r.
            num=E*(1<<(ell-1))*factorial(y)*factorial(z)
            den=norm*r**(ell-2)
            assert abs(num-den)*r <= den*4*ell*(ell+3)
    assert types and out==out[::-1]
    return out,types

def angular(R):
    d=len(R)-1
    a=[comb(d,j) for j in range(d+1)]
    v=[0]*(d+1)
    for i,weight in enumerate(R):
        for j,x in enumerate(a): v[j]+=weight*x
        if i<d:
            h=[a[0]]
            for x in a[1:-1]: h.append(x-h[-1])
            a=[x-y for x,y in zip([0]+h,h+[0])]
    g=gcd(*v)
    return [x//g for x in v]

def cur(K,b):
    return [4*(((j+1)*(j+2)*K[j+2] if j+2<len(K) else 0)
               -(j+b)**2*x) for j,x in enumerate(K)]

def sgn_at(p,m):
    # Evaluate at m/2^42 with exact integers.
    a=p[-1]; g=0
    for c in p[-2::-1]:
        g+=42; a=a*m+(c<<g)
    return (a>0)-(a<0)

def certify(d,eps,parts):
    beta=(sum(parts)+eps)%2
    ell=2*(d+beta); L=ell+2
    r=128*L*L*(L+3)*(1<<(L//2))+eps
    A,na=row(parts,r,beta,d)
    K,nk=row(parts,r,beta,d+1)
    A,K=angular(A),angular(K); C=cur(K,beta)
    # The binomial model is cos(ell*theta) or sin(ell*theta).
    # If relative coefficient error is <=delta, trigonometric errors
    # for the function and its second derivative are bounded by
    # delta*2^(ell/2) and ell² times that number, respectively:
    # majorize differentiation by cos(theta)*d_sin+sin(theta)*d_cos.
    # At our r the first error is <=1/(32L) for BOTH rows.
    # At each model anchor |model preceding row|=sin(2theta)>=2/ell.
    # On a bracket of half-width 1/(4L²) it varies by <=1/(4L).
    # At the bracket ends the anchor itself has magnitude >=1/(16L).
    # Thus K and -C have the same strict sign throughout every bracket.
    # Independently certify the actual roots by rational mesh signs.
    D=1<<42
    pts=[-D]
    theta=[((j+1) if beta else (j+0.5))*pi/ell for j in range(d)]
    for z in reversed(theta):
        width=1/(4*L*L)
        pts.extend([round(D*cos(2*(z+width))),round(D*cos(2*(z-width)))])
    pts.append(D)
    assert all(l<r for l,r in zip(pts,pts[1:]))
    for j,m in enumerate(pts):
        orient=(-1)**(d+1+(j+1)//2)
        assert sgn_at(K,m)==orient and sgn_at(C,m)==-orient
        if 0<j<len(pts)-1:
            assert sgn_at(A,m)==(-1)**(d+j//2)
    # d disjoint sign changes exhaust A. The complementary d+1 gaps
    # exhaust the degrees of K and C, so neither vanishes in a bracket.
    return r,na+nk

check_identity()
patterns=[(),(4,),(3,2),(1,3,1,2),(2,1,2,3,2)]
count=anchors=types=0
for k,d in enumerate(list(range(1,13))+[16,24,32,48,64,80]):
    for eps in (0,1):
        p=patterns[(k+eps)%len(patterns)]
        r,nt=certify(d,eps,p)
        count+=1; anchors+=d; types+=nt
    if d in (12,32,64,80):
        print("through degree",d,"cases,anchors,monomial-row norms",count,anchors,types,
              "last prefix and insertion",p,r,flush=True)
```
