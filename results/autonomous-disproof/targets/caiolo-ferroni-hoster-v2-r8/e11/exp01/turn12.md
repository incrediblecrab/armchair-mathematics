```python
from fractions import Fraction as F
from functools import cache

# Linearize the generating function from turn 11: F(t)=A(t)/B(t),
# A(t)=t B(ut)+A(ut), B(t)=(1-vt)B(ut)+(w/u)t A(ut).
# Set b1=-Y, b2=W for B(t)=sum b_m t^m. Then
# v=(1-u)Y, w=(1-u)(1-u^2)W-u*v^2. The b_m decay supergeometrically.
# This gives a shorter, sharper rank-independent test.

def bounds(Q, verbose=False):
    U=F(1,Q)
    r=F(1,32)
    # Complex box |Y|<=3, |W|<=2, for Cauchy's derivative estimate.
    V=3
    W=2+9*U
    def step(m,b,c):
        return (V*U**(m-1)*b + W*U**(2*m-4)*c/(1-U**(m-1)))/(1-U**m)
    T=step(3,2,3)
    if step(4,T,2)>T*r or step(5,r,1)>r*r: return False
    # |b_m|<=T*r^(m-3) for m>=3. Let H_n=U_(n-1)(x/2).
    # B divisible by 1-xt+t² iff
    # Y=x-sum_{m>=3} b_m H_(m-2), W=1-sum_{m>=3} b_m H_(m-1).
    # |H_n|<=n; |H'_n|<=binom(n+1,3) by differentiating its generating function.
    E=T*(2-r)/(1-r)**2
    J=4*E
    if E>=F(1,4): return False
    Ex=T/(1-r)**4  # sum binom(k+3,3) r^k
    delta=(Ex+J)/(1-J)
    deriv=2*(1-E)*(1-delta)-(2+E)*delta
    wmin=(1-U)*(1-U**2)*(1-E)-U*(2+E)**2
    if min(deriv,wmin)<=0: return False
    # Hence a unique fixed point on the real box, with w>0, and
    # 2 W Y' - Y W'>0 so s=v/sqrt(w) strictly increases with x.
    # Set D=B/(1-xt+t²), N=A/(t*A'(0)), C=N/D. Then C_0=D_0=N_0=1.
    # D_k=sum_{m>=k+2} b_m H_(m-k-1), k>=1.
    # Componentwise majorize |C-1| by (Ntail+Dtail)/(1-Dtail) as a SERIES.
    dt=T/(1-r)**3
    dp=T/(1-r)**4
    if dt>=1: return False
    y=r*U
    nt=(2+E)*U+(1+E)*U**2+T*U**3/(1-y)
    np=(2+E)*U+2*(1+E)*U**2+T*U**3*(3-2*y)/(1-y)**2
    m0=(nt+dt)/(1-dt)
    m1=(np+(1+m0)*dp)/(1-dt)
    if m0>=1: return False
    # For a=sum C_k cos(k theta), uniformly in n:
    # |L_n/(a*A'(0))-H_n| <= sum_{k>=1}(2k-1)|C_k| / (1-m0).
    # The omitted convolution tail k>=n contributes at most k-1, not k.
    e=(2*m1-m0)/(1-m0)
    # Select an angle after j*pi/d with (-1)^j H_d=lambda; existence
    # follows before (j+1/2)*pi/d, where |H_d|>=1. All comparisons exact.
    lam=(int(10000*e)+1)*F(1,10000)
    margin=1-lam**2-2*lam-4*e-4*e*(lam+e)
    if not (e<lam<1 and margin>0): return False
    if verbose:
        down=lambda z: F(int(z*10**5),10**5)
        up=lambda z: -F((-z*10**5).__floor__(),10**5)
        print("all ranks, q >=",Q,"contraction <=",up(J),"w >=",down(wmin),
              "2WY'-YW' >=",down(deriv),"uniform error <=",up(e),
              "lambda",lam,"prefix margin >=",down(margin))
    return True

good=[Q for Q in range(2,129) if bounds(Q)]
print("smallest certified uniform threshold:",min(good))
for Q in sorted({min(good),32,64}):
    assert bounds(Q,True)

# Exact cross-check: independently solve the nonlinear coefficient recurrence
# and verify B*F=A over Q for multiple parameters, not using any cut test.
for u in (F(1,2),F(1,4),F(1,32)):
    for Y,W in ((F(7,4),F(15,16)),(F(1,3),F(31,32))):
        v=(1-u)*Y
        w=(1-u)*(1-u*u)*W-u*v*v
        b=[1,-Y,W]
        L=[0,1/(1-u)]
        for n in range(2,25):
            L.append((v*L[-1]-w*sum(u**(i-1)*L[i]*L[n-1-i]
                                      for i in range(1,n-1)))/(1-u**n))
            if n>2:
                b.append((-v*u**(n-1)*b[-1]+w*u**(2*n-4)*b[-2]/(1-u**(n-1)))/(1-u**n))
            assert sum(b[i]*L[n-i] for i in range(n))==u**(n-1)*b[n-1]/(1-u**n)
print("independent linearization checks:",6*23)
```
