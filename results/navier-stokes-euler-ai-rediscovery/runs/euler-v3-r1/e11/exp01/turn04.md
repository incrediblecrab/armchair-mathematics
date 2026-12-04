```python
# Full-space pressure in the first Lagrangian step: isolate the part of
# p_zz,tt(0,0) from the four vacuum gaps and the unbounded exterior.
# There u=0 but u_t=-grad p, so the differentiated stress is 2 grad p ⊗ grad p.
import sympy as S
from functools import lru_cache

Q = S.Rational
r, x = S.symbols("r x")
eps = Q(1, 2**512)
def pt(a): return (a, a)
def add(a,b): return (a[0]+b[0], a[1]+b[1])
def mul(a,b):
    v = [i*j for i in a for j in b]
    return (min(v), max(v))
def scale(a,c): return mul(a,pt(c))
def isum(v):
    a = pt(0)
    for b in v: a = add(a,b)
    return a
def out(a, den=1000):
    return S.floor(a[0]*den)/den, S.ceiling(a[1]*den)/den

R = [1,3,9,27,64]
amp = [pt(1), (-Q(260023,20000000),-Q(650057,50000000)),
       (Q(4651799,100000000),Q(23259,500000)),
       (-Q(2079621,20000000),-Q(1299763,12500000)),pt(1)]
d = (-Q(18095741817,10000),-Q(9047865997,5000))
e = (Q(27144189781,5000), Q(5428840903,1000))
D = lambda g: S.expand(r*S.diff(g,r))
fc = S.expand((2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13)
fm = S.expand(r**13*(r-1)**6*(2-r)**6)
for c in [-12,-8,1]: fm = S.expand(D(fm)+c*fm)
psi = S.expand(r**4*(r-1)**4*(2-r)**4)
# Profiles are pairs (interior ball, unit collar), zero outside radius 2.
f = [(r,fc),(0,fm),(0,psi)]
h = [tuple(S.expand((2*g+D(g))/6) for g in F) for F in f]

@lru_cache(None)
def moment(n,F,G):
    z = S.Integer(0)
    for i,(u,v) in enumerate(zip(F,G)):
        p = S.expand(r**n*u*v)
        if p == 0: continue
        for term in S.Add.make_args(p):
            a,k = term.as_coeff_exponent(r)
            assert not a.has(r) and k != -1 and (i != 0 or k > -1)
            z += a/(k+1) * (1 if i == 0 else S.Integer(2)**(k+1)-1)
    return z

@lru_cache(None)
def gram(n,F,G):
    # For L²(r^n dr), ||g(./lambda)||=lambda^((n+1)/2)||g||.
    # FTC in log radius and 1<=amplitude<=lambda imply
    # ||g_sm-g|| <= eps*(||g||+4||Dg||) on these seven powers.
    assert -7 <= n <= 6 and (1+eps)**7 < 2
    DF,DG = tuple(map(D,F)),tuple(map(D,G))
    M = sum(moment(n,Z,Z) for Z in (F,G,DF,DG))
    I = moment(n,F,G)
    return I-11*eps*M,I+11*eps*M

def mean(poly):
    return sum(c/(i+1) for (i,),c in S.Poly(poly,x).terms() if i%2 == 0)
P = {l:S.legendre(l,x) for l in [2,4,6]}
w = 1-x*x
def mode(i,l,n):
    # (4pi)^-1 integral of u⊗u : Hess(r^n P_l), including the scaling R.
    p,dp = P[l],S.diff(P[l],x)
    ang = [n*(n-1)*p*P[2]**2,
           2*(n-1)*dp*w*P[2]*3*x,
           (n*p+w*S.diff(dp,x)-x*dp)*w*9*x*x]
    tor = (n*p-x*dp)*w
    if i == 4:
        k = isum(scale(a,mean(tor*x**b)) for b,a in
                 [(0,mul(d,d)),(2,scale(mul(d,e),2)),(4,mul(e,e))])
        z = mul(k,gram(n,f[2],f[2]))
    else:
        F,H = (f[0],h[0]) if i==0 else (f[1],h[1])
        if i==0: ang[0] += tor
        z = isum(scale(gram(n,U,V),mean(A)) for U,V,A in
                 [(F,F,ang[0]),(F,H,ang[1]),(H,H,ang[2])] if mean(A))
    return scale(mul(z,mul(amp[i],amp[i])), S.Integer(R[i])**(n+1))

# Axisymmetry and the angular polynomial degrees truncate after l=6:
# IBP transfers Legendre derivatives onto polynomials of degree <=6.
# The singular monopole is zero (Hess 1=0); constants do not enter grad p.
A = {(i,l):mode(i,l,l) for i in range(5) for l in P}
B = {(i,l):mode(i,l,-l-1) for i in range(1,5) for l in P}

@lru_cache(None)
def stress_angle(l,n,k,m):
    # 2 grad p⊗grad p : Hess[∂zz(1/(4pi*r))], after azimuth integration.
    # ∂zz(1/r)=2*r^-3*P2. 'mean' includes 1/2 from averaging in x.
    p,q = P[l],P[k]
    dp,dq,z = S.diff(p,x),S.diff(q,x),P[2]
    dz = S.diff(z,x)
    return 4*mean(12*z*n*p*m*q -4*w*dz*(n*p*dq+m*q*dp)
                  +(w*S.diff(dz,x)-x*dz-3*z)*w*dp*dq)

gaps = []
for i in range(5):
    lo = 2*R[i]*(1+eps)
    hi = S.Integer(R[i+1]) if i<4 else None
    # Smoothed supports can extend up to lo. The gap starts there.
    modes = {(l,-l-1):isum(A[j,l] for j in range(i+1)) for l in P}
    if hi is not None:
        modes.update({(l,l):isum(B[j,l] for j in range(i+1,5)) for l in P})
    terms = []
    for (l,n),a in modes.items():
        for (k,m),b in modes.items():
            ang = stress_angle(l,n,k,m)
            if ang == 0: continue
            power = n+m-4
            assert power != 0 and (hi is not None or power<0)
            integ = ((hi**power if hi is not None else 0)-lo**power)/power
            terms.append(scale(mul(a,b),ang*integ))
    gaps.append(isum(terms))
    print("vacuum after shell R =",R[i],": p_zz,tt contribution in",out(gaps[-1]))
print("sum of vacuum contributions:",out(isum(gaps)))
# Since J''''(0)=12-p_zz,tt(0,0) for the matched jets, this is the
# vacuum contribution to the t^4 coefficient of (1-t)^-1 - J(t).
print("vacuum contribution to fourth-order stretch loss:",out(scale(isum(gaps),Q(1,24))))
```
