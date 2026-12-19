```python
import sympy as S

x, y, z = S.symbols("x y z", nonnegative=True)
def C2(t): return t*(t-1)/2
def C3(t): return t*(t-1)*(t-2)/6

# A nonnegative-coefficient numerator and a positive-coefficient denominator
# certify an inequality throughout the indicated orthant, not just at integers.
def certify(label, expr):
    num, den = S.fraction(S.cancel(expr))
    pn, pd = S.Poly(num,x,y,z), S.Poly(den,x,y,z)
    if pd.LC()<0:
        pn, pd = -pn, -pd
    assert min(pn.coeffs() or [0])>=0
    assert min(pd.coeffs())>=0 and pd.eval({x:0,y:0,z:0})>0
    print(label, ":", S.factor(pn.as_expr())/S.factor(pd.as_expr()))

# Row charging. If row weights are <=t, with sum <=d+R for d=1 or 2,
# their total cubic cost is <= R*C3(t)/(t-d). For a nonzero cubic term
# charge d free units there; other terms can be charged at the same rate.
s = x+3
for d in (1,2):
    certify("increasing cubic charge, free units "+str(d),
            C3(s+1)/(s+1-d)-C3(s)/(s-d))
certify("increasing cubic charge per squared unit",
        C3(s+1)/(s+1)**2-C3(s)/s**2)

# At a minimal feasible b let B=sum(b), O=b_isolate, C=B-O.
# If C>0 there is one overloaded leaf i (u_i+v_i>k), and O<l=u_i+v_i-k.
# For j!=i, the hub budget gives u_j<v_i-h; the disjoint-edge test gives
# u_j<=k-v_i. Thus both spoke weights at j are <=floor((k-1)/2).
# The largest edge t=k-q for q<=2, t>=3, must then be a spoke of i:
# h<min(u_i,v_i). Its hub and leaf residual rows sum to <=q+O and <=q+B.
# Disjoint edges have weight <=q and hence zero cubic cost.
for q in (0,1,2):
    k=x+3+q
    t=k-q
    d=max(1,q)
    R=C3(t)/(t-d)
    A=C2(k-1)
    J=2*C2((k-1)/2)
    certify("isolate-unit margin q="+str(q), A-2*R)
    certify("nonisolate-unit margin q="+str(q), A-R-J)
    if q:
        certify("constant margin q="+str(q), C3(k-1)-C3(t))
    else:
        assert S.expand(C3(k-1)-C3(k)+A)==0
        # The saturated case spends one unit of O before charging both rows.
        # If O=0, the hub residual row and all disjoint edges vanish.
        # No paying leaf meets a nonzero edge; one free unit of B suffices.
        certify("saturated with O=0, remaining B-unit margin", A-R)

# Monotonicity when adding one to b_i with k fixed at a feasible point.
# Unsaturated row: cap k-1, sum <=k+A0, A0 the nonneighbor mass.
# At sum <=k the most expensive row is (k-1,1); excess units cost <=k-2,
# whereas each unit of A0 contributes k-1 to the linear increment.
#
# Saturated ij: U=mass off {i,j}, A0=nonneighbor mass at i, N=U-A0.
# If another incident weight is positive, their sum <=A0, so A0>=1.
# C2(p)<=(k-1)(p-1) for every nonzero residual weight p<=k.
# Also e2(b off {i,j})>=A0*N, enough to pay for sum p_v*b_v<=k*N.
p=x+2
k=p+y
certify("saturated residual pair charge (p=1 is zero)",
        (k-1)*(p-1)-C2(p))
A0=1+x
N=y
certify("saturated cross mass charge", (k-1)*N+A0*N-k*N)
# A single saturated edge with no other heights except at its endpoints
# has V=0. One off-edge unit repairs it to P=0 before monotone increases.
k, a1, a2, B = S.symbols("k a1 a2 B")
Vsingle=(k+a1+a2+B)**3-sum((3*(k+a1+a2+B)-2*w)*w**2 for w in (a1,a2,B)) \
        -k**3-3*(a1+a2)*k**2-6*a1*a2*k
print("single saturated edge, endpoint masses a1,a2 and one outside mass B: V =",
      S.factor(Vsingle))
assert S.expand(Vsingle.subs(B,0))==0

# Independent, asymmetric spoke perturbations: k=2, any binary spokes,
# hub edge h=0,1,2 and O arbitrary above the hub lower bound. z=(1,1,0,...).
n, O, m = S.symbols("n O m", integer=True) # m = number of unit spokes
for h in range(3):
    a=2+O
    P=C3(a-1)-((a-O-1)*C2(O)+C3(O))-C3(S.Integer(h))
    V=a**3-(3*a-2*O)*O**2-h**3-m
    assert S.expand(P)==0
    print("binary spokes, h =",h,": P =",S.expand(P),", V =",S.expand(V))
```
