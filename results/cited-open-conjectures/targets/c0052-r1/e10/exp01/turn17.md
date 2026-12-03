```python
from math import comb, factorial
from fractions import Fraction as Q
from functools import lru_cache
import sympy as sp

# Test whether the curvature actually converges to -L² at rate N^-2,
# uniformly over compositions at fixed anchor degree. The key is to pair
# y,z-symmetric source monomials BEFORE bounding a large insertion.

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j]+=x*y
    return tuple(v)

@lru_cache(None)
def fac(b,y):
    # After multiplying V/ny by (1+b/r)*y!*(r/2)^(1-y), this
    # polynomial at x=1/r works including the exceptional case y=0.
    v=(1,)
    if y:
        for t in (b,)+tuple(b+y-2*j for j in range(1,y)):
            v=mul(v,(1,t))
    assert len(v)==y+1 and v[0]==1 and (v[1] if y else 0)==b*y
    return v

def summand(l,b,c,y,g):
    # g=a/(a+r), so the determinant, after removing a common factor,
    # is AFFINE in g. It suffices to check g=0,1. x=1/r.
    S=b+c; z=l-y; D=g*l+(1-g)*S
    det=(D,c*y+b*z-(l-S)*(1-g)*S,-(l-S)*(1-g)*b*c)
    return mul(det,mul(fac(b,y),fac(c,z)))

def value(v,x):
    z=0
    for a in v[::-1]: z=z*x+a
    return z

def uniform_reset():
    states=entries=0
    for l in range(2,27,2):
        R=8*l*l
        for S in range(0,l+1,2):
            for b in range(S//2+1):
                c=S-b
                for g in (0,1):
                    D=g*l+(1-g)*S
                    if not D: continue
                    states+=1
                    # Twice the paired common term, including the full
                    # angle-independent quadratic determinant correction.
                    model=(2*D,D*S*l+S*l-2*(l-S)*(1-g)*S,
                           -2*(l-S)*(1-g)*b*c)
                    assert model[0]*R*R+model[1]*R+model[2]>D*R*R
                    for y in range(l+1):
                        z=l-y
                        p=summand(l,b,c,y,g); q=summand(l,c,b,y,g)
                        err=[u+v-(model[k] if k<3 else 0)
                             for k,(u,v) in enumerate(zip(p,q))]
                        assert err[:2]==[0,0]
                        # Absolute-coefficient certificate for EVERY r>=R.
                        # Evaluate sum_{k>=2}|err_k| R^{2-k} without fractions.
                        e=err[-1]; h=0; num=abs(e)
                        for v in reversed(err[2:-1]):
                            h+=1; num=num+abs(v)*R**h
                        assert num<=16*D*l**4*R**h
                        entries+=1
    print("paired determinant: source/endpoints, coefficient polynomials",
          states,entries,"all had identical constant AND linear coefficients",flush=True)

    # Degree-independent proof of the bound checked above:
    # Each P_b(y)P_c(z) has l factors 1+t/r, |t|<=2l. With h=2l²/r
    # its remainder after the linear part is <=h²/(1-h), and its
    # deviation from 1 is <=h/(1-h). The normalized determinant's
    # deviation is <=2l/r: b+c<=l, D>=S, and (1-g)*S/D<=1.
    # After pairing, its full deviation and the two linear product
    # terms have an angle-independent average. The remaining error
    # is <=(h²+(2l/r)*h)/(1-h). The common model is >=1-2l/r.
    # Thus relative coefficient error is <=16*l^4/r² for r>=8*l².
    #
    # For the potential in turn 16 the lower-row part of the large-block
    # reset was already O_l(r^-2). Its Fourier part is now O_l(r^-2)
    # too, since the parity-binomial model has no interior Fourier
    # coefficients and all paired models have positive weights.
    # Small blocks contract the normalized potential by 1-1/l; they
    # increase M=N+1 by a factor <=1+1/(8l²). Hence they preserve
    # K_l/M². This last rational inequality holds for every l>=2:
    x=sp.symbols('x',nonnegative=True)
    t=x+2
    cert=sp.Poly(sp.cancel(64*t**5*(1-(1-1/t)*(1+1/(8*t*t))**2)),x)
    assert min(cert.all_coeffs())>0
    print("squared-rate small-block contraction polynomial:",cert.as_expr())

def sharpness():
    # Compute actual curvature, not only coefficient errors, on one-block
    # families. At degree 1 the anchor is central; at degree 2 both are
    # noncentral and symmetry gives the same ratio at both.
    H,s=sp.symbols('h s')
    def falling(x,k):
        return sp.prod(x-j for j in range(k))/factorial(k)
    def luc(k):
        return sp.cancel(2*H*falling(H+k,2*k)/(H+k))
    def angular(d):
        # The omitted one-block multiplicative factor is independent of j.
        return sp.Poly(sum(luc(j)*luc(d-j)*(s-1)**j*(s+1)**(d-j)
                           for j in range(d+1)),s).as_expr()
    for d in (1,2):
        A,K=angular(d),angular(d+1)
        C=4*((1-s*s)*sp.diff(K,s,2)-s*sp.diff(K,s))
        field=sp.QQ.frac_field(H)
        a,k,c=[sp.Poly(v,s,domain=field) for v in (A,K,C)]
        assert a.gcd(k).degree()==0
        ratio=(c*k.invert(a)).rem(a)
        assert ratio.degree()==0
        L=2*(d+1)
        deviation=sp.factor(ratio.LC()+L**2)
        scaled=sp.limit((2*H)**2*deviation,H,sp.oo)
        assert scaled!=0
        print("prefix (2h), i=h-"+str(d)+", h>="+str(d+1),
              "exact fprev''/fprev + L² =",deviation,
              "; limit after multiplication by N² =",scaled,flush=True)
uniform_reset()
sharpness()
```
