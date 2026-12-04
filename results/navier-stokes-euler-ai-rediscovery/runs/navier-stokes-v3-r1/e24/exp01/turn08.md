```python
import sympy as S
# Test streams quadratic in the physical axial coordinate, allowing both
# a varying quadratic coefficient and a varying midline (tilted Hessian).
# u=1+x=s/s0, y=sqrt(2/s0)*z. Normalize h_yy(0)=1.
# h=A(x)y^2/2+B(x)y+C(x); V=C-B^2/(2A); D=det Hess(h)>0.
# Write d so L/M=1-d*h. Then (1+x)h_xx+h_yy=Tr-F*x-lambda*h,
# F=lambda/d-Tr. Resonance: 4*lambda*D=k^2*Tr^2.
D,a,q,l,d,F=S.symbols("D a q l d F", real=True, nonzero=False) if False else S.symbols("D a q l d F",real=True)
Tr=1+D+q*q
def jets(N):
    A=[S.Integer(1),a]; B=[S.Integer(0),q]; C=[S.Integer(0),S.Integer(0)]
    for j in range(N-1):
        for row,src in [(C,(Tr if j==0 else -F if j==1 else 0)-A[j]),(A,0),(B,0)]:
            row.append(S.expand((src-l*row[j]-j*(j+1)*row[j+1])/((j+2)*(j+1))))
    return A,B,C
def prod(U,V,i):
    return sum(U[j]*V[i-j] for j in range(i+1) if j<len(U) and i-j<len(V))
def power(U,p,N):
    assert U[0]==1
    V=[S.Integer(1)]
    for i in range(1,N+1):
        V.append(S.factor(sum(((p+1)*j-i)*U[j]*V[i-j] for j in range(1,i+1))/i))
    return V
def constraints(n):
    N=2*n
    A,B,C=jets(N+2)
    I=power(A,-1,N)
    B2=[prod(B,B,j) for j in range(N+3)]
    H=[S.factor((2*C[j]-prod(B2,I,j))/D) for j in range(2,N+3)]
    G=power(A,-S.Rational(1,2),N)
    # Lagrange inversion for the pushforwards under t=x*sqrt(H(x)).
    # Isochrony means the even part of dx/dt/sqrt(A) is 1. Twist
    # determines the even part after weighting by (1+x)^-1.
    J=power(H,-S.Rational(N+1,2),N)
    R=[prod(G,J,j) for j in range(N+1)]
    return S.factor(R[N]), S.factor(sum((-1)**j*R[N-j] for j in range(1,N+1))
                             -(2*D*d)**n/S.binomial(N,n))
P,W=constraints(1)
print("first period condition:",P)
print("first weighted difference:",W)
FF=S.solve(W,F)[0]
print("F from weighted difference:",S.factor(FF))
p=S.factor(P.subs(F,FF))
print("first period after elimination:",p)
print("parameter relation lambda=d(F+Tr):",S.factor(l-d*(FF+Tr)))
# On the reflection-symmetric subbranch eliminate F and lambda and see
# what the first two conditions demand of the amplitude slope a.
l0=S.solve((l-d*(FF+Tr)).subs(q,0),l)[0]
print("symmetric, lambda =",l0)
print("symmetric first period times denominator:",
      S.factor(S.together(p.subs({q:0,l:l0})).as_numer_denom()[0]))
```

