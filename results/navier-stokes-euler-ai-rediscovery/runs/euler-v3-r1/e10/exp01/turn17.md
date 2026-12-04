```python
# Compute the entire pressure-rate residual even OFF the initial-pressure
# calibration surface. Write H_j = rho^j P_j(mu), p-Q = A2 H2 + A4 H4
# modulo a constant in the ball. Across the core AND collar the change
# from the conditionally calibrated u_t is exactly -grad(A2 H2+A4 H4).
import sympy as s
m = s.symbols('m')
S = 1-m*m
P = lambda j: s.legendre(j,m)
avg = lambda p: sum(v/(k[0]+1) for k,v in s.Poly(p,m).terms() if k[0]%2==0)
f, Df, DDf, I = s.symbols('f Df DDf I')
h, Dh = (2*f+Df)/6, (2*Df+DDf)/6
# Entries represent rho*Jacobian; radial-angular entries suppress sin(theta).
# The core swirl does not contract with the Hessian of an axial harmonic.
def G(a,b,Da,Db):
    return [[Da,-s.diff(a,m)-b,0],
            [Db,a+m*b-S*s.diff(b,m),0],
            [0,0,a+m*b]]
U = G(f*P(2),-h*s.diff(P(2),m),Df*P(2),-Dh*s.diff(P(2),m))
for j in (2,4):
    a,b = -j*P(j), s.diff(P(j),m)
    W = G(a,b,(j-1)*a,(j-1)*b)
    src = s.expand(2*sum(U[i][k]*W[k][i]*(S if (i==0)!=(k==0) else 1)
                         for i in range(3) for k in range(3)))
    # Actual source is rho^(j-3)*src. Verify its complete angular support.
    assert sum((2*l+1)*avg(src*P(l))*P(l) for l in range(0,j+3,2)).expand() == src
    assert (src.subs({f:1,Df:1,DDf:1})+3*j*(j-1)*P(j-2)).expand()==0
    print("increment per unit A%d:" % j)
    for l in range(0,j+3,2):
        a = j-l-2
        # I = integral rho^a f dr over the collar. Integration by parts
        # uses f(1)=Df(1)=1, f=Df=0 at its outer end, D=rho*d/dr.
        collar = avg(src*P(l)).subs({f:I,Df:-1-(a+1)*I,DDf:a+(a+1)**2*I})
        q = -3*j*(j-1) if l==j-2 else 0
        # The interior Green integral for q*rho^l P_l contributes BOTH
        # a harmonic term and a particular term. Only l=0 harmonic is gauge.
        harm = s.factor(collar+s.Rational(q,2*(2*l+1)))
        particular = -s.Rational(q,4*l+6)
        if l and harm:
            print("  coefficient of H_%d:" % l,harm,"[I has radial weight %d]" % a)
        if particular:
            print("  coefficient of rho^2 H_%d:" % l, particular)
```

