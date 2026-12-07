```python
import sympy as s

# Give the rate-16 dictionary value a standalone integer polynomial
# and rational isolating interval. Use only exact field operations.
r = s.Rational
a, b = s.sqrt(2041), s.sqrt(1321)
K = s.QQ.algebraic_field(a, b)
def F(x): return K.from_sympy(s.sympify(x))
zero, one, t, k = map(F, [0, 1, r(1,16), r(5,11)])
X = [(-1,1), ((a-149)/90,-(61+a)/120), (r(1,4),-r(31,16)),
     (r(64,209),1), (1,1), ((211-b)/150,-(59+b)/120)]
X = [tuple(map(F,x)) for x in X]
def columns(X,t,E,G):
    H,L,D,M,R,N = X
    f = [E*(H[i]-D[i]) for i in (0,1)]
    g = [G*(R[i]-D[i]) for i in (0,1)]
    p = []
    for h,x,(u,v) in [(H,L,f),(D,M,[-j-l for j,l in zip(f,g)]),(R,N,g)]:
        det = h[0]*x[1]-h[1]*x[0]
        p.extend([(u*x[1]-t*v*x[0])/det,(t*v*h[0]-u*h[1])/det])
    return p
P,Q = columns(X,t,one,zero),columns(X,t,zero,one)
def stats(p):
    A,B = [sum((m*x[i]**2 for m,x in zip(p,X)),zero) for i in (0,1)]
    return sum(p,zero), A, A-k*B
sp,ap,dp = stats(P)
sq,aq,dq = stats(Q)
C = (ap*dq-aq*dp)/(sp*dq-sq*dp)
theta = F(a+b)
def coords(y):
    c = [s.QQ.to_sympy(v) for v in reversed(y.to_list())]
    return s.Matrix((c+[0]*4)[:4])
mult = s.Matrix.hstack(*(coords(C*theta**j) for j in range(4)))
Y = s.Symbol("Y")
poly = s.Poly(mult.charpoly(Y).as_expr(),Y).clear_denoms(convert=True)[1].primitive()[1]
assert poly.is_irreducible
lo, hi = r(66419370,10**8), r(66419371,10**8)
assert poly.count_roots(lo,hi)==1
print("primitive minimal polynomial coefficients, descending:",poly.all_coeffs())
print("isolating interval:",lo,hi)

# Determine the exact leading finite-rate correction from the certified
# tree formula. Prime denotes d/dt at t=0 with t=1/rho.
X = list(map(s.Matrix,[(-1,1),(-1,-1),(r(1,4),-r(31,16)),
                        (r(1,4),1),(1,1),(1,-1)]))
Xp = [s.zeros(2,1) for _ in X]
for i,slope in [(1,-r(3,4)),(3,0),(5,r(5,4))]:
    h,x = X[i-1],X[i]
    du = x[0]*(x[1]-h[1])/x[1]
    Xp[i] = s.Matrix([du,slope*du])
def rawjet(E,G):
    f,g = E*(X[0]-X[2]),G*(X[4]-X[2])
    masses,derivatives = [],[]
    for i,v in zip([0,2,4],[f,-f-g,g]):
        M=s.Matrix.hstack(X[i],X[i+1])
        Mp=s.Matrix.hstack(Xp[i],Xp[i+1])
        p=M.inv()*s.Matrix([v[0],0])
        pp=M.inv()*(s.Matrix([0,v[1]])-Mp*p)
        masses.extend(p); derivatives.extend(pp)
    return s.Matrix(masses),s.Matrix(derivatives)
p,pp=rawjet(1,0); q,qp=rawjet(0,1)
P=s.Matrix.hstack(p,q); Pp=s.Matrix.hstack(pp,qp)
k=r(5,11)
def moment_rows(d):
    return (s.Matrix([[x[d]**2 for x in X]]),
            s.Matrix([[2*x[d]*y[d] for x,y in zip(X,Xp)]]))
A,Ap=moment_rows(0); B,Bp=moment_rows(1)
T=s.Matrix.vstack(s.ones(1,6),A-k*B)
Tp=s.Matrix.vstack(s.zeros(1,6),Ap-k*Bp)
weights=(T*P).inv()*s.Matrix([1,0])
wp=-(T*P).inv()*(Tp*P+T*Pp)*weights
C0=(A*P*weights)[0]
C1=((Ap*P+A*Pp)*weights+A*P*wp)[0]
assert C0==r(5,8) and C1>0
print("limit shifts d_L,d_M,d_N:",[Xp[i][0] for i in (1,3,5)])
print("certified common optimum = ",C0," + ",C1,"/rho + O(1/rho^2)")
```
