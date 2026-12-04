```python
# Diagnostic before interval validation: recover both accelerations by full-space
# Leray projection, using the *unsmoothed* profiles. Subtract 6 u⊗u from the
# twice-differentiated stress: its residual vanishes in the calibrated affine
# ball, removing the singular kernel there. No vacuum region is discarded.
import numpy as np
import sympy as S
from math import comb
from functools import lru_cache
from numpy.polynomial import Legendre, Polynomial

r = S.symbols("r")
Q = S.Rational
D = lambda g: S.expand(r*S.diff(g,r))
fc = S.expand((2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13)
fm = r**13*(r-1)**6*(2-r)**6
for k in [-12,-8,1]:
    fm = S.expand(D(fm)+k*fm)
psi = S.expand(r**4*(r-1)**4*(2-r)**4)

def moment(f,n):
    m = 0
    for term in S.Add.make_args(S.expand(f**2*r**n)):
        a,b = term.as_coeff_exponent(r)
        assert not a.has(r) and b != -1
        m += a*(S.Integer(2)**(b+1)-1)/(b+1)
    return m

t = [Q(163510543032379189121221729847,171386999270697789875552256000),
     -Q(11267931727777876204037977033,12633670231954294225112137728),
     -Q(40451972925718311719007596611,57506202036206521332793344000)]
s = [Q(38309805613740350696704908404977476,17194402941011477413461229),
     -Q(424436736824881920361298451473837568,3529696096693553285932357925),
     -Q(187463547481252007848147866980808192,262205995754378244097832303)]
Rs = [3,9,27]
V = S.Matrix([[Q(1,R**(j+1)) for R in Rs] for j in [2,4,6]])
b3 = V.inv()*S.Matrix([-a/b for a,b in zip(t,s)])
bs = [S.real_root(v,3).evalf(55) for v in b3]
Y = Q(4,21)*(moment(D(fc)-fc,-5)+moment(D(fm)-fm,-5)*
             sum(b*b/R**4 for b,R in zip(bs,Rs)))
J2,J4 = [moment(psi,-j-1)/64**j for j in [2,4]]
e = S.sqrt(231*Y/(16*J4))
d = (Q(105*123,140*16)/(J2*e)-e)/3
d,e = float(d),float(e)

@lru_cache(None)
def bern(f,den):
    p = S.Poly(S.cancel(f*r**den),r).shift(1)
    n = p.degree()
    return np.array([float(sum(p.nth(k)*Q(comb(i,k),comb(n,k)) for k in range(i+1)))
                     for i in range(n+1)])
def radial(f,den,z):
    co = bern(f,den)
    n = len(co)-1
    return sum(c*comb(n,i)*(z-1)**i*(2-z)**(n-i) for i,c in enumerate(co))/z**den

x,wx = np.polynomial.legendre.leggauss(18)
wx = wx/2
w = 1-x*x
ls = np.arange(0,9,2)
P = np.array([Legendre.basis(l)(x) for l in ls])
Px = np.array([Legendre.basis(l).deriv()(x) for l in ls])
# Angular differentiation in the Gauss cardinal basis.
def cardinal(nodes):
    return [Polynomial.fromroots(np.delete(nodes,i))/
            np.prod(nodes[i]-np.delete(nodes,i)) for i in range(len(nodes))]
Dx = np.array([g.deriv()(x) for g in cardinal(x)])
hrr = 24*P[1]
hrt = 24*x                       # actual r-theta entry = sin(theta)*hrt
htt = 2*(3*w-3*x*x-3*P[1])
hpp = 3-15*x*x
def H(A,B):
    a,b,c = A
    u,v,z = B
    return hrr*a*u+w*(hrt*(a*v+b*u)+htt*b*v+hpp*c*z)

q, qw = np.polynomial.legendre.leggauss(8)
q,qw = (1+q)/2,qw/2
# Integration from 0 to a Gauss node, including contributions within its cell.
I = np.array([g.integ()(q)-g.integ()(0) for g in cardinal(q)]).T
edges = np.array([0,1,2,3,6,9,18,27,54,64,128])
def compute(N):
    widths = np.repeat(np.diff(edges)/N,N)
    bases = np.concatenate([a+(b-a)*np.arange(N)/N for a,b in zip(edges,edges[1:])])
    R = (bases[:,None]+widths[:,None]*q).ravel()[:,None]
    dr = (widths[:,None]*qw).ravel()[:,None]
    def sl(k): return slice(8*N*k,8*N*(k+1))
    u,du,ddu = [tuple(np.zeros((len(R),len(x))) for _ in range(3)) for _ in range(3)]
    def fill(k,F,W):
        for j,(A,B,C) in enumerate([u,du,ddu]):
            A[sl(k)] = F[j]*P[1]
            B[sl(k)] = -(2*F[j]+F[j+1])*x/2
            C[sl(k)] = W[j]
    fill(0,[R[sl(0)]]*4,[R[sl(0)]]*3)
    for k,R0,amp,g,den in [(1,1,1,fc,13)]+[
            (3+2*i,R0,float(bs[i]),fm,0) for i,R0 in enumerate(Rs)]:
        F=[]
        for _ in range(4):
            F.append(amp*radial(g,den,R[sl(k)]/R0))
            g=D(g)
        fill(k,F,F if k==1 else [0]*3)
    g=psi
    for U in [u,du,ddu]:
        U[2][sl(9)] = radial(g,0,R[sl(9)]/64)*(d+e*x*x)
        g=D(g)

    # Minus r*(u.grad)v, in components (radial, theta/sin, phi/sin).
    def forcing(U,V,DV):
        a,b,c=U
        f,g,h=V
        df,dg,dh=DV
        return (-a*df+w*(b*(f@Dx)+b*g+c*h),
                -a*dg-b*(x*g-w*(g@Dx)+f)+x*c*h,
                -a*dh-b*(x*h-w*(h@Dx))-c*(f+x*g))
    def primitive(v,rev):
        Z = v.reshape(len(widths),len(q),-1)
        full = np.einsum("cqk,q,c->ck",Z,qw,widths)
        M = qw[None,:]-I if rev else I
        part = np.einsum("ij,cjk,c->cik",M,Z,widths)
        if rev:
            past = np.vstack([np.cumsum(full[:0:-1],axis=0)[::-1],np.zeros(len(ls))])
        else:
            past = np.vstack([np.zeros(len(ls)),np.cumsum(full[:-1],axis=0)])
        return (past[:,None,:]+part).reshape(len(R),-1),full.sum(axis=0)
    # Δp=div F. f_l=proj(r F_r), beta_l=proj(-∂_x[(1-x²)r F_theta/sin]).
    # L,R are inward/outward Newton potentials of beta-l*f, beta+(l+1)*f.
    def project(G,DG=None):
        f,g,h = G
        fl=(f*wx)@P.T*(2*ls+1)
        beta=(g*w*wx)@Px.T*(2*ls+1)
        L,total=primitive(R**ls*(beta-ls*fl),False)
        L=L/R**(ls+1)
        Right,_=primitive(R**(-ls-1)*(beta+(ls+1)*fl),True)
        Right=Right*R**ls
        p=-(L+Right)/(2*ls+1)
        ar=(-(ls+1)*L+ls*Right)/(2*ls+1)
        scaled=(ar@P,g+p@Px,h)
        out=tuple(z/R for z in scaled)
        if DG is None: return out
        DA=(((ls+1)**2*L+ls**2*Right)/(2*ls+1)-beta)@P
        DB=DG[1]+(fl-ar)@Px
        Dout=tuple((dd-z)/R for dd,z in zip((DA,DB,DG[2]),scaled))
        return out,Dout,-total/(2*ls+1)/128.**(ls+1)

    G=forcing(u,u,du)
    DG=tuple(a+b for a,b in zip(forcing(du,u,du),forcing(u,du,ddu)))
    a,Da,ext=project(G,DG)
    G1=tuple(c+z for c,z in zip(forcing(a,u,du),forcing(u,a,Da)))
    b=project(G1)

    # Check the jet calibration independently in the affine ball.
    mid=np.argmin(abs(R.ravel()-0.5))
    jet=[max(np.max(abs(z[mid]-m*v[mid])) for z,v in zip(Z,u)) for Z,m in [(a,1),(b,2)]]
    contrib=(2*H(a,a)+2*H(u,b)-6*H(u,u))@wx
    vals=[np.sum((dr/R**3).ravel()[sl(k)]*contrib[sl(k)]) for k in range(1,10)]
    # In the infinite exterior p_l(r)=ext_l*(128/r)^(l+1).
    z=q[:,None]
    pp=ext*z**(ls+1)
    aa=((pp*(ls+1))@P,pp@Px,np.zeros((len(q),len(x))))
    # Exterior integral in z is a polynomial; use 18 nodes instead of 8.
    zz=((1+x)/2)[:,None]
    pp=ext*zz**(ls+1)
    aa=((pp*(ls+1))@P,pp@Px,np.zeros((len(x),len(x))))
    vals.append(np.sum(wx*zz.ravel()**3*((2*H(aa,aa))@wx))/128.**4)
    print("cells/piece",N,"affine residuals at r~1/2 for u_t, u_tt:",jet)
    print("pzz,tt+12, by consecutive regions from [1,2] through exterior:",
          np.array(vals))
    print("full t^4 stretch-loss coefficient (diagnostic, not an enclosure):",sum(vals)/24)

for N in [16,48]:
    compute(N)
```
