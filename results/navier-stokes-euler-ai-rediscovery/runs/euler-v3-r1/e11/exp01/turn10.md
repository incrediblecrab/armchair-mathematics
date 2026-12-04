```python
# Independent full-space Lagrangian jet calculation. This is a convergence
# diagnostic for the unsmoothed profiles, not a validated positive-time step.
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
import sympy as S
from functools import lru_cache
from math import comb, ceil, log
from numpy.polynomial.legendre import Legendre, leggauss, legvander

r = S.symbols("r")
Q = S.Rational
D = lambda g: S.expand(r*S.diff(g,r))
fc = S.expand((2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13)
fm = r**13*(r-1)**6*(2-r)**6
for k in [-12,-8,1]:
    fm = S.expand(D(fm)+k*fm)
psi = S.expand(r**4*(r-1)**4*(2-r)**4)

def moment(f,n):
    a = 0
    for term in S.Add.make_args(S.expand(f**2*r**n)):
        c,j = term.as_coeff_exponent(r)
        assert j != -1
        a += c*(S.Integer(2)**(j+1)-1)/(j+1)
    return a

t = [Q(163510543032379189121221729847,171386999270697789875552256000),
     -Q(11267931727777876204037977033,12633670231954294225112137728),
     -Q(40451972925718311719007596611,57506202036206521332793344000)]
s = [Q(38309805613740350696704908404977476,17194402941011477413461229),
     -Q(424436736824881920361298451473837568,3529696096693553285932357925),
     -Q(187463547481252007848147866980808192,262205995754378244097832303)]
Rs = [3,9,27]
V = S.Matrix([[Q(1,R**(j+1)) for R in Rs] for j in [2,4,6]])
bs = [S.real_root(v,3).evalf(60) for v in V.inv()*S.Matrix([-a/b for a,b in zip(t,s)])]
Y = Q(4,21)*(moment(D(fc)-fc,-5)+moment(D(fm)-fm,-5)*sum(
    b*b/R**4 for b,R in zip(bs,Rs)))
J2,J4 = [moment(psi,-j-1)/64**j for j in [2,4]]
e = S.sqrt(231*Y/(16*J4))
d = (Q(105*123,140*16)/(J2*e)-e)/3
d,e = float(d),float(e)

@lru_cache(None)
def bern(f,den):
    p = S.Poly(S.cancel(f*r**den),r).shift(1)
    n = p.degree()
    return [float(sum(p.nth(k)*Q(comb(i,k),comb(n,k)) for k in range(i+1)))
            for i in range(n+1)]

def profile(f,den,z):
    co = bern(f,den)
    n = len(co)-1
    return sum(c*comb(n,i)*(z-1)**i*(2-z)**(n-i) for i,c in enumerate(co))/z**den

order = 8
x,wx = leggauss(3*order+4)
wx = wx/2
w,q = 1-x*x,np.sqrt(1-x*x)
P,Px,Pxx = [np.array([Legendre.basis(l).deriv(j)(x) for l in range(3*order+1)])
             for j in range(3)]
y,wy = leggauss(8)
h,wh = (1+y)/2,wy/2
primitive = np.array([Legendre.basis(i).integ(lbnd=-1)(y)/2
                      for i in range(len(y))]).T @ np.linalg.inv(legvander(y,len(y)-1))

def compute(N,cut):
    edges = [2.**-cut,1,2,3,6,9,18,27,54,64,128,128*2.**cut]
    grid = []
    for i,(l,u) in enumerate(zip(edges,edges[1:])):
        k = ceil(log(u/l)*N/3) if i in (0,10) else N
        grid.extend(np.linspace(log(l),log(u),k+1)[:-1])
    grid = np.array(grid+[log(edges[-1])])
    widths = np.diff(grid)
    R = np.exp((grid[:-1,None]+widths[:,None]*h).ravel())
    def conv(src,lam,reverse,bc):
        # Causal convolution in log(r) with exp(-lam*distance).
        # Reversing both cells and Gauss nodes handles the integral to infinity.
        f = src.reshape(len(widths),len(h),-1)
        dw = widths
        if reverse:
            f,dw = f[::-1,::-1],dw[::-1]
        z = dw[:,None,None]*lam
        g = f*np.exp(z*h[None,:,None])
        partial = np.einsum("ij,cjk,c->cik",primitive,g,dw)
        end = np.einsum("i,cik,c->ck",wh,g,dw)
        decay = np.exp(-z[:,0,:])
        start = np.zeros_like(end)
        start[0] = bc
        for j in range(1,len(dw)):
            start[j] = decay[j-1]*(start[j-1]+end[j-1])
        out = np.exp(-z*h[None,:,None])*(start[:,None,:]+partial)
        if reverse:
            out = out[::-1,::-1]
        return out.reshape(len(R),-1)

    # xi/r=(a,sin(theta)*b,sin(theta)*c) in the orthonormal spherical frame.
    # Radial column passed separately; other columns are exact angular derivatives.
    def gradient(a,b,c,ax,bx,cx,ar,br,cr):
        return np.stack([np.stack(row,axis=-1) for row in [
            [ar,-q*(ax+b),-q*c],
            [q*br,a+x*b-w*bx,-x*c],
            [q*cr,x*c-w*cx,a+x*b]]],axis=-2)

    F = np.zeros((3,len(R),1))
    W = np.zeros((2,len(R),len(x)))
    inside = R<1
    F[:,inside,0] = R[inside]
    W[:,inside,:] = R[inside,None]
    for i,(rad,amp,g,den) in enumerate([(1,1,fc,13)]+[
            (k,float(b),fm,0) for k,b in zip(Rs,bs)]):
        take = (R>=rad)&(R<=2*rad)
        for j in range(3):
            F[j,take,0] = amp*profile(g,den,R[take]/rad)
            if i==0 and j<2:
                W[j,take,:] = F[j,take]
            g=D(g)
    outer = (R>=64)&(R<=128)
    for j,g in enumerate([psi,D(psi)]):
        W[j,outer,:] = profile(g,0,R[outer,None]/64)*(d+e*x*x)
    F /= R[None,:,None]
    W /= R[None,:,None]
    f,df,ddf = F
    c,cr = W
    cx = np.zeros_like(c)
    cx[outer] = profile(psi,0,R[outer,None]/64)*(2*e*x)/R[outer,None]
    b0 = -(f+df/2)
    H = [None,gradient(f*P[2],b0*x,c,f*Px[2],b0,cx,
                       df*P[2],-(df+ddf/2)*x,cr)]
    traces = [None,np.trace(H[1],axis1=-2,axis2=-1)]
    losses = [0.,0.]
    for n in range(2,order+1):
        # det(I+grad xi)=1 and sum_i grad(dot X_i) cross grad(X_i)=curl u0.
        div = np.zeros_like(traces[1])
        curl = np.zeros((*div.shape,3))
        for i in range(1,n):
            j = n-i
            div += (np.einsum("...ij,...ji->...",H[i],H[j])-traces[i]*traces[j])/2
            if i<j:
                curl += ((j-i)/n)*np.cross(H[i],H[j]).sum(axis=-2)
            for k in range(1,j):
                div -= np.einsum("...i,...i->...",H[i][...,0,:],
                                 np.cross(H[k][...,1,:],H[j-k][...,2,:]))
        ls = np.arange(0,3*n+1,2)
        odd = np.arange(1,3*n+1,2)
        dl = (div*wx)@P[ls].T*(2*ls+1)
        wl = np.zeros_like(dl)
        ll = ls[1:]
        wl[:,1:] = -(curl[...,2]*q*wx)@Px[ll].T*((2*ll+1)/(ll*(ll+1)))
        # G=A-l*B, F=A+(l+1)*B, where A multiplies P_l in a and
        # B multiplies -P'_l in b. These solve independent radial ODEs.
        sg = dl-ls*wl
        G = conv(sg,ls+3,False,sg[0]/(ls+3))
        FF = np.zeros_like(G)
        FF[:,1:] = -conv(dl[:,1:]+(ll+1)*wl[:,1:],ll-2,True,0.)
        A = ((ls+1)*G+ls*FF)/(2*ls+1)
        B = (FF-G)/(2*ls+1)
        C = (curl[...,0]*wx)@P[odd].T*((2*odd+1)/(odd*(odd+1)))
        a,b,c = A@P[ls],-B@Px[ls],C@Px[odd]
        ax,bx,cx = A@Px[ls],-B@Pxx[ls],C@Pxx[odd]
        ar = div-2*a-2*x*b+w*bx
        br = curl[...,2]/q-b-ax
        cr = -curl[...,1]/q-c
        H.append(gradient(a,b,c,ax,bx,cx,ar,br,cr))
        traces.append(div)
        # On the north axis xi_z/r=sum A_l. Sample the innermost
        # Gauss node; move it inward on refinement to check the center limit.
        losses.append(1-A[0].sum())
    return np.array(losses[2:])

ans = []
for N,cut in [(16,15),(32,20)]:
    z=compute(N,cut)
    ans.append(z)
    print("cells per collar:",N,"core cutoff 2^-",cut)
    print("stretch-loss coefficients t^2 through t^8:",[float(a) for a in z])
print("relative changes, orders 4 through 8:",
      abs(ans[1][2:]-ans[0][2:])/np.maximum(1,abs(ans[1][2:])))
print("Eulerian vs Lagrangian quartic difference:",ans[1][2]-79051800.82566938)
```
