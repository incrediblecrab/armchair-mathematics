```python
from math import comb, gcd, cos, pi
from collections import defaultdict
from functools import lru_cache
import sympy as sp

# Replace the exponential large-insertion threshold by r >= 64 L^3,
# L=2*(d+1+beta), uniformly in the prefix and anchor degree d.
# Avoid exponential cancellation losses by tracking the angular generating
# function *before* extracting its homogeneous term.

def symbolic_checks():
    r,a,b,c,y,z=sp.symbols('r a b c y z')
    ell=y+z; S=b+c; u=(ell-S)/2
    ny=(r+b+y)/2; nz=(r+c+z)/2
    vy=ny-y; wz=nz-z
    R=(a+r-u)*(ny*nz-vy*wz)-u*(vy*nz+ny*wz+2*vy*wz)
    norm=r*(a*ell+r*S)
    assert sp.expand(2*R-norm-(a+r)*(c*y+b*z)+(ell-S)*(r*S+b*c))==0

    # On matching parity, [v^y] exp(m asinh(v/r)) =
    # (2/r)^y * m/(m+y) * binom((m+y)/2,y).
    # Both sides have initial values 1,m/r and satisfy the same step-2
    # recurrence, by (r²+v²)g''+v g'-m²g=0.
    m,v=sp.symbols('m v',positive=True)
    g=sp.exp(m*sp.asinh(v/r))
    assert sp.simplify(((r*r+v*v)*g.diff(v,2)+v*g.diff(v)-m*m*g)
                       .subs(r,sp.symbols('R',positive=True)))==0
    n=(m+y)/2
    step=(2/r)**2*(m+y)/(m+y+2)*(n+1)*(n-y)/((y+1)*(y+2))
    assert sp.cancel(step-(m*m-y*y)/(r*r*(y+1)*(y+2)))==0

    # Put Y=i sin(theta), Z=cos(theta), so |Y+Z|=1. Multiply the
    # coefficient of v^ell by ell!, and project y onto its required
    # parity (average the evaluations at Y and -Y).
    #
    # G=exp((r+b)asinh(Yv/r)+(r+c)asinh(Zv/r)) = exp((Y+Z)v)exp(E).
    # If ||E||_L = sum |E_j| L^j <= U < 1, then the normalized
    # coefficient differs from (Y+Z)^ell by <= U/(1-U):
    # ell!/(ell-j)! <= L^j. All asinh coefficients have modulus <=1.
    # Since b+c<=ell<=L, with x=L/r, U can be taken as
    # L²/r + (2r+L)*x³/(1-x²).
    #
    # The determinant correction 2R/norm multiplies each coefficient by
    # 1 - (ell-S)(rS+bc)/norm + (a+r)(cy+bz)/norm.
    # Its constant correction has modulus <= x*(1+x/4). For its linear
    # correction use Y*d_Y G = G*(1+b/r)*Yv/sqrt(1+(Yv/r)^2),
    # and (a+r)*S/norm <= 1/r. Thus the total deviation is at most
    # (U + x*(1+x/4) + x*(1+x)/(1-x²))/(1-U).
    w,q=sp.symbols('w q',nonnegative=True)
    L=sp.symbols('L',positive=True)
    x=L/r
    U=L**2/r+(2*r+L)*x**3/(1-x**2)
    num=U+x*(1+x/4)+x*(1+x)/(1-x*x)
    sizes=[]
    for expr in (1-x,1-U,1-U-32*L*num):
        expr=sp.factor(expr.subs(r,(64+q)*L**3))
        nd=sp.fraction(sp.cancel(expr.subs(L,4+w)))
        pair=[]
        for h in nd:
            pol=sp.Poly(h,w,q)
            cs=pol.coeffs()
            assert pol.eval({w:0,q:0})>0 and min(cs)>0
            pair.append(len(cs))
        sizes.append(tuple(pair))
    print("symbolic determinant, asinh recurrence, uniform error < 1/(32L): verified",
          "positive numerator/denominator monomial counts",sizes,flush=True)

    # Every monomial contributes a positive scalar times the same model
    # plus this bounded error. Summing and normalizing preserves the bound.
    # Bernstein's trigonometric inequality bounds the SECOND derivative
    # error by ell²/(32L), because the angular error has degree <=ell.
    # The models are cos(ell*theta) for beta=0, sin(ell*theta) for beta=1.
    # At a model anchor the preceding (frequency L) model has magnitude
    # sin(2theta)>=2/ell. In a bracket of radius 1/(4L²) it moves by
    # <=1/(4L), while the anchor model has modulus >=1/(16L) at both
    # ends. Hence all d actual anchors are bracketed, and the preceding
    # function and minus its second derivative have the same strict sign
    # throughout the brackets, not merely at the model roots.

def B(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def prefix(p):
    if not p: return {(1,0,0):1}
    r=p[-1]; out=defaultdict(int)
    for (a,b,c),weight in prefix(p[:-1]).items():
        for h in range(r+1):
            for j in range(r-h+1):
                k=r-h-j; T,Y,Z=a+r-h,b+r-j,c+r-k
                U,V,W=B(T,h),B(Y,j),B(Z,k)
                if not U*V*W: continue
                u,v,w=B(T-1,h-1),B(Y-1,j-1),B(Z-1,k-1)
                e=(U*V-u*v)*W-(u*V+U*v+2*u*v)*w
                if e: out[T-h,Y-j,Z-k]+=weight*e
    return dict(out)

def row(p,r,d):
    beta=(sum(p)+r)%2
    ell=2*(d+beta); out=[0]*(d+1)
    for (a,b,c),weight in prefix(p).items():
        S=b+c
        if S>ell: continue
        u=(ell-S)//2; T=a+r-u
        U=B(T,u); norm=r*(a*ell+r*S)
        for j in range(d+1):
            y=2*j+beta; z=ell-y
            ny,nz=(r+b+y)//2,(r+c+z)//2
            R2=norm+(a+r)*(c*y+b*z)-(ell-S)*(r*S+b*c)
            e,rem=divmod(U*comb(ny,y)*comb(nz,z)*R2,2*T*ny*nz)
            assert rem==0 and e>0
            out[j]+=weight*e
    assert out==out[::-1] and min(out)>0
    return out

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
    return [4*(((j+1)*(j+2)*K[j+2] if j+2<len(K) else 0)-(j+b)**2*x)
            for j,x in enumerate(K)]

def sgn(p,m):
    a=p[-1]; g=0
    for c in p[-2::-1]:
        g+=42; a=a*m+(c<<g)
    return (a>0)-(a<0)

def verify(p,d,eps):
    beta=(sum(p)+eps)%2; ell=2*(d+beta); L=ell+2
    r=64*L**3+eps
    A,K=angular(row(p,r,d)),angular(row(p,r,d+1))
    C=cur(K,beta)
    D=1<<42; pts=[-D]
    theta=[((j+1) if beta else (j+0.5))*pi/ell for j in range(d)]
    for t in reversed(theta):
        width=1/(4*L*L)
        pts.extend([round(D*cos(2*(t+width))),round(D*cos(2*(t-width)))])
    pts.append(D)
    assert all(l<r for l,r in zip(pts,pts[1:]))
    # The mesh proposal used floats; all its sign certificates are integer.
    for j,m in enumerate(pts):
        orient=(-1)**(d+1+(j+1)//2)
        assert sgn(K,m)==orient and sgn(C,m)==-orient
        if 0<j<len(pts)-1:
            assert sgn(A,m)==(-1)**(d+j//2)
    return r

symbolic_checks()
cases=[(),(4,),(3,2),(4,1,1,2),(2,1,2,3,2),(3,1,4,1,5,9)]
ct=anc=gaps=0
for k,d in enumerate(list(range(1,13))+[16,24,32,48,64,80,96,128]):
    for eps in (0,1):
        p=cases[(k+eps)%len(cases)]
        r=verify(p,d,eps)
        ct+=1; anc+=d; gaps+=d+1
    if d in (12,48,80,128):
        print("through d",d,"cases, anchors, paired inflection gaps",ct,anc,gaps,
              "last prefix, last block",p,r,flush=True)
```
