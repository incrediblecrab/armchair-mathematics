```python
import sympy as s
from fractions import Fraction as F

# Test the sharp geodesic PSD constraint, including for primitive graphs
# with m1 >= k. It needs no arithmetic hypothesis on beta, k, or theta1.
# At fixed beta=q+1/q>2 and t=g2 the Gram matrix of the d oriented edge
# vectors on a diameter geodesic, divided by 1-u1, is affine in t:
# diagonal 2; off-diagonal at separation j is g_(j+1)-g_j.
#
# For positive growth w=(t-1/q)/(q-1/q), the only possible obstruction
# to PSD is detected by the single edge-vector test v_i=2i-d-1.
# Proof: on zero-sum vertex coefficients the vertex Gram form, up to a
# positive scale, is
#   [q-(q-1)w] K - w/z (a b' + b a'),
# where K_ij=q^(-|i-j|), z=q^d, a_i=q^i, b_i=q^(d-i).
# The first coefficient is positive since t<=3<1+beta. Reflection splits
# this into a positive antisymmetric block and a symmetric block with
# one negative rank-one update. In the symmetric block the sharp test
# maximizes ((a+b)'y)^2/(y'Ky) subject to sum(y)=0. Since
# a+b=z*K*(e0+ed), the optimizer is proportional to e0+ed minus a
# multiple of K^(-1)*1. The latter is constant on interior positions
# and equal at the endpoints. Hence the optimizer has vertex weights
# (d-1,-2,...,-2,d-1), precisely the differences of v above.
#
# Evaluate this exact test AT the strict-drop threshold. At pure decay
# t=1/q the path Gram is positive definite, and the drop margin is
# negative. Thus if the threshold quadratic form is <=0, every strict
# hit at that beta is impossible in every realized Q-first graph.
x = s.symbols("x")     # x=beta-2>0
def P(a): return s.Poly(a,x,domain=s.ZZ)
def path_test(d):
    n=d-2
    # g_i=B_i+t*A_i
    A=[P(0),P(1)]
    B=[P(1),P(0)]
    for _ in range(2,d):
        for v in (A,B):
            v.append(P(x+2)*v[-1]-v[-2])
    drop=lambda v:n*n*v[n]-(2*n+1)*sum(v[:n],P(0))
    den,num=drop(A),-drop(B)
    assert all(c>0 for c in den.all_coeffs())
    v=[2*i-d-1 for i in range(1,d+1)]
    T=[den*b+num*a for a,b in zip(A,B)]
    form=2*sum(i*i for i in v)*den
    for j in range(1,d):
        form+=2*sum(i*k for i,k in zip(v,v[j:]))*(T[j]-T[j-1])
    pol,rem=s.div(form,P(x))
    assert rem.is_zero
    _,pol=pol.primitive()
    roots=[(ab,m) for ab,m in pol.intervals(eps=s.Rational(1,10000),inf=0)]
    return num,den,pol,roots

for d in range(5,19):
    num,den,pol,roots=path_test(d)
    print("d",d,"threshold-path form / (beta-2): sign at 0+",
          s.sign(pol.eval(0)),"sign at infinity",s.sign(pol.LC()),
          "positive roots (x=beta-2)",roots)
    if d<=8:
        print("  primitive sign polynomial, descending coefficients:",pol.all_coeffs())

# Rational-beta control where even the SHARP conditional geodesic PSD
# allows a formal reversal. Exhibit t strictly between the two bounds,
# verify all leading Gram minors, and explicitly distinguish from a graph.
found=False
for d in range(5,19):
    num,den,pol,_=path_test(d)
    for X in (F(1,100),F(1,20),F(1,10),F(1,2),F(1)):
        z=s.Rational(X.numerator,X.denominator)
        if pol.eval(z)<=0: continue
        beta=z+2
        t0=s.Rational(num.eval(z),den.eval(z))
        def edge(t):
            g=[s.Integer(1),t]
            for _ in range(2,d): g.append(beta*g[-1]-g[-2])
            H=s.Matrix(d,d,lambda i,j:2 if i==j else g[abs(j-i)]-g[abs(j-i)-1])
            return g,H
        v=s.Matrix([2*i-d-1 for i in range(1,d+1)])
        h0=(v.T*edge(t0)[1]*v)[0]
        slope=(v.T*edge(t0+1)[1]*v)[0]-h0
        assert h0>0 and slope<0
        t1=t0-h0/slope
        hi=min(t1,s.Integer(3))
        if hi<=t0: continue
        t=(hi+t0)/2
        g,H=edge(t)
        if min(g)<=0: continue
        assert all(H[:i,:i].det()>0 for i in range(1,d+1))
        R=[i*i/sum(g[:i]) for i in range(1,d+1)]
        assert R[-3]>max(R[-2:])
        print("Sharpness control ONLY, no graph: d,beta,t =",d,beta,t)
        print("  strict threshold, path PSD upper bound:",t0,t1)
        print("  exact R_(d-2), R_(d-1), R_d:",*R[-3:])
        found=True
        break
    if found: break
```
