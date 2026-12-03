```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
import sympy as sp

# Certify the curvature sign for EVERY prefix when its last block has
# r >= 32 L^2, L=2*(d+1+beta). Use a frequency-weighted norm, so
# errors near the endpoints are compared with sin(2 theta), not 1.
def symbolic():
    w,q=sp.symbols('w q',nonnegative=True)
    L=4+w
    r=(32+q)*L**2
    x=3*L/(2*r)
    U=3*L**2/(2*r)+(2*r+L)*x**3/(1-x**2)
    B=L/r*(1+L/(4*r))+x*(1+L/r)/(1-x**2)
    counts=[]
    for f in (1-x,1-U,1-U-8*(U+B)):
        top,bot=sp.fraction(sp.cancel(f))
        pols=[sp.Poly(p,w,q) for p in (top,bot)]
        for p in pols:
            assert p.eval({w:0,q:0})>0 and min(p.coeffs())>0
        counts.append(tuple(len(p.coeffs()) for p in pols))
    print("r >= 32 L^2: positive numerator/denominator monomials",counts,
          flush=True)

# For one source x^a y^b z^c, S=b+c<=ell<=L, set norm=r*(a*ell+r*S).
# The determinant multiplies the coefficient of Y^y Z^(ell-y) by
# 1-Q0+(a+r)*(c*y+b*(ell-y))/norm, where
# Q0=(ell-S)*(r*S+b*c)/norm. Other factors are common to the row.
#
# Before parity projection, its generating function is
# exp((r+b)asinh(Yv/r)+(r+c)asinh(Zv/r)). Remove the angular phase:
# Y=(1-w)/2, Z=(1+w)/2, w=exp(-2i theta); hence Y+Z=1.
# Use the absolute coefficient norm with weights L^k 2^j for v^k w^j.
# If exp(v+E) is the generating function, ||E|| <= U as above:
# ||Y||=||Z||=3/2, and every asinh coefficient has modulus <=1.
# For the determinant correction, y acts by Y*d_Y, i.e. insertion of
# (1+b/r)*Yv/sqrt(1+(Yv/r)^2), and analogously for ell-y. Since
# (a+r)*S/norm<=1/r, Q0 plus the norm of the insertions is <=B.
# The map ell![v^ell] exp(v) is a contraction for this norm. Thus
# H(w), the normalized unprojected output, has ||H-1||_2 <=
# (U+B)/(1-U)<1/8. Positive sums of source rows inherit the bound.
#
# Let h_k=cos(k theta) for beta=0 and sin(k theta) for beta=1.
# Restoring the phase and projecting gives sum H_j h_(ell-2j).
# |h_(ell-2j)| <= |h_ell| + j sin(2 theta) on the open quadrant.
# Consequently both the normalized f and -f''/ell² differ from h_ell
# by at most (|h_ell|+sin(2 theta))/8; the derivative multiplier
# (ell-2j)^2/ell² is at most 1 for 0<=j<=ell.
# At ANY actual anchor of frequency ell=L-2 this implies
# |h_ell|<=sin(2 theta)/7. By the angle addition formula,
# |h_L| >= (sqrt(48)/7 - 1/7) sin(2 theta) > sin(2 theta)/2.
# The preceding f and -f'' therefore both have the sign of h_L.
# The d+1 alternating model extrema also certify d real simple anchors.

def coeff(m,n):
    E=[1,m]
    for j in range(n-1):
        E.append((m*m-j*j)*E[j])
    return E[:n+1]

@lru_cache(40)
def basis(l):
    a=tuple(comb(l,k) for k in range(l+1))
    out=[a]
    for _ in range(l):
        g=[a[0]]
        for x in a[1:-1]:
            g.append(x-g[-1])
        assert g[-1]==a[-1]
        a=tuple(x-y for x,y in zip(g+[0],[0]+g))
        out.append(a)
    return tuple(zip(*out))

def B(n,k):
    return comb(n,k) if 0<=k<=n else 0

def check(a,b,c,r,l):
    S=b+c; u=(l-S)//2; T=a+r-u
    norm=r*(a*l+r*S)
    assert S<=l and S%2==0 and norm>0
    A=coeff(r+b,l); C=coeff(r+c,l)
    weights=[]
    ratio=None
    for y in range(l+1):
        z=l-y
        R2=norm+(a+r)*(c*y+b*z)-(l-S)*(r*S+b*c)
        weights.append(comb(l,y)*A[y]*C[z]*R2)
        if (b+r-y)%2: continue
        j=(b+r-y)//2; k=(c+r-z)//2
        Y,Z=b+r-j,c+r-k
        V,v=B(Y,j),B(Y-1,j-1); W,w=B(Z,k),B(Z-1,k-1)
        # Cancel the (possibly enormous) common x-binomial. This is
        # T times the exact forest determinant divided by binom(T,u).
        det=T*(V*W-v*w)-u*(v*W+V*w+2*v*w)
        assert det>0
        if ratio is None: ratio=(weights[-1],det)
        assert weights[-1]*ratio[1]==det*ratio[0]
    den=norm*(2*r)**l
    err=0
    for j,col in enumerate(basis(l)):
        h=sum(x*y for x,y in zip(col,weights))
        err+=abs(h-(den if j==0 else 0))<<j
    assert 8*err<den
    return Q(err,den)

def run():
    symbolic()
    ct=0; mx=Q(0); at=None
    for l in (2,4,6,8,10,12,16,24,32,48,64,96,128):
        L=max(4,l)
        for eps in (0,1):
            r=32*L**2+eps
            states=([(S,b) for S in range(0,l+1,2)
                      for b in range(S+1)] if l<=12 else
                    [(S,b) for S in sorted(set((0,2,l//4*2,l-2,l)))
                     for b in sorted(set((0,S//2,S)))])
            for S,b in states:
                for a in (int(not S),r*r+1):
                    er=check(a,b,S-b,r,l)
                    if er>mx: mx,at=er,(l,r,a,b,S-b)
                    ct+=1
        if l in (12,48,128):
            print("through frequency",l,"source rows checked",ct,
                  "maximum weighted error lies in dyadic interval",
                  (int(mx*65536),int(mx*65536)+1),"/65536 at",at,flush=True)
run()
```
