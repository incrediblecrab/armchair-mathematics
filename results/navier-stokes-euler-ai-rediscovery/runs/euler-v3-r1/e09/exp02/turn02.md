```python
from fractions import Fraction as Q
from math import comb, factorial

# b_m is the extremal (+m*k_i,+k_j) linearized horizontal velocity
# multiplier after stripping off (-|k_j|*A_i[j]/2)^m / m!.
# Its alternating binomial transform accounts for ALL orderings of the
# two partner leaves, not just iterates of the cubic doubled packet.
def moments(k, L, N):
    rho2 = Q(L*L, k*k)
    b = [Q(1)]
    for m in range(N):
        b.append(b[-1]*(m*m+rho2-1)/((m+1)**2+rho2))
    return b

for k,L in ((1,2),(1,3),(2,1),(2,3),(3,1),(3,2)):
    b = moments(k,L,256)
    print("target",k,"partner",L)
    for N in (2,4,8,16,32,64,128,256):
        S = sum((-1)**m*comb(N,m)*b[m] for m in range(N+1))
        print(N, "+" if S>0 else "-" if S<0 else "0",
              str(S) if N<=8 else format(float(S),".9g"))
        if k==1 and L==2 and N<=8:
            print("  filtered d_1 u_3 Taylor coefficient:", Q(N*N,factorial(N+1))*S)
```
