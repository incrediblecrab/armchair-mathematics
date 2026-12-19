```python
from math import isqrt
import sympy as sp

# A is the sum of ell_v*C_v, M is the sum of q_v*C_v on supports,
# P is the total weight of core-to-arm edges. Strictly positive summed
# deletions give A+M < P/2. Stripping outer leaves saves at least
# P-M-Q, where Q is the cross term on edges joining two stripped supports.
# Since q_v<1, Q <= M/2. Savings <1 therefore imply A+M/4 < 1/2.
d, ell, q = sp.symbols("d ell q")
print("support compensation identity residual:",
      sp.expand((d-1)*(ell+q/4) - (sp.Rational(1,8)+(d-sp.Rational(5,4))*ell)
                - ((d-1)*q+ell-sp.Rational(1,2))/4))
# For b=0, d*ell>1/8. For b=1, the identity gives
# (d-1)*(ell+q/4)>1/8. With C_v>=k_v/sqrt(d_v*Delta)
# this yields S=sum_core 1/sqrt(d_v) < 4 sqrt(Delta).

# Exact projection of the specified scalar box. Use only Delta<=N+1,
# t^2<4Delta, n<=N+t+1, r<=3p+j, and the two bounds with constant C.
# For fixed p, N^2 < C*(6p+2j)*(N+1) is equivalent to N<=C*(6p+2j).
def cutoff(C,j):
    def at(p):
        N=C*(6*p+2*j)
        D=N+1
        return N,D,isqrt(4*D-1)
    def relaxed(p):
        N,D,t=at(p)
        e=p**3-C*C*D*D
        return e<=0 or e*e<=4*C**4*D**3
    # The relaxed upper side divided by p^3 is decreasing: it is a
    # positive sum of (a*p+b)^u/p^3 for u=2 and 3/2.
    lo,hi=0,1
    while relaxed(hi): hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if relaxed(m): lo=m
        else: hi=m
    top=lo
    while True:
        N,D,t=at(lo)
        n=N+t+1
        if lo**3 < C*C*D*n: break
        lo-=1
    return dict(C=C,j=j,p=lo,N=N,Delta=D,t=t,n=n,r=3*lo+j,
                real_relaxation_p_floor=top,
                packing_slack=C*C*D*n-lo**3,
                index_slack=2*C*D*(3*lo+j)-N*N)
for C,j in ((24,2),(4,2),(4,0)):
    print("largest N in scalar relaxation:",cutoff(C,j))
```
