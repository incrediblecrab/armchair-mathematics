```python
from math import comb, factorial
from fractions import Fraction

# A(x)-r B(x) = 32^d d! i^(-d) H_{N,r}(-1/2+i x/32).
def centered(d):
    A, B = [0]*(d+1), [0]*(d+1)
    for j in range(d+1):
        p = [1]
        for k in range(1, d+1):
            c = 32*(k-j)-16
            p = [c*u+v for u,v in zip(p+[0], [0]+p)]
        a = comb(d,j)**2
        b = 2*comb(d-2,j-1) if 1 <= j < d else 0
        for h,v in enumerate(p):
            A[h] += a*v
            B[h] += b*v
    for h in range(d+1):
        if (d-h)%2:
            assert A[h] == B[h] == 0
        elif (d-h)%4 == 2:
            A[h], B[h] = -A[h], -B[h]
    return A,B

def jet(p,x):
    v = dv = 0
    for c in reversed(p):
        dv,v = x*dv+v,x*v+c
    return v,dv

for N in (12,20,32,48,64):
    d = N-1
    A,B = centered(d)
    C,D = centered(d-1)
    scale = 32**(2*d-2)*factorial(d)*factorial(d-1)
    best = witness = None
    neg = zero = 0
    for j in range(32*N+1):
        a,ap = jet(A,j)
        b,bp = jet(B,j)
        c,cp = jet(C,j)
        e,ep = jet(D,j)
        for r in range(1,N//2+1):
            w = ((ap-r*bp)*(c-(r-1)*e)
                 -(a-r*b)*(cp-(r-1)*ep))
            if best is None or w < best[0]:
                best = (w,r,j)
            zero += w == 0
            if w < 0:
                neg += 1
                q = Fraction(j,32)
                candidate = (q.denominator,q.numerator,r,w)
                if witness is None or candidate < witness:
                    witness = candidate
    w,r,j = best
    print("N",N,"evaluations",(32*N+1)*(N//2),"negative",neg,"zero",zero,
          "minimum at (r,q,W)",(r,str(Fraction(j,32)),str(Fraction(w,scale))),flush=True)
    if witness:
        den,num,r,w = witness
        print("certificate (N,r,q,W)",N,r,Fraction(num,den),Fraction(w,scale),flush=True)
```
