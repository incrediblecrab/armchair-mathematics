```python
from fractions import Fraction as F
from math import gcd
import sympy as sp

# Test the whole classical-parameter range on the FORMAL DUAL side.
# This includes growing terms, without restricting to dual polar graphs,
# prime-power bases, integral alpha, bounded valency, or bounded diameter.
# A reversal on the formal dual counts only if it can be a graph.

Q, k, y, z = sp.symbols("Q k y z", positive=True)
# y,z are the first two nonprincipal eigenvalues of the original graph.
# Write X_i=(1-Q^-i)/(1-Q^-1); the first two Q-cosine rows are linear
# and quadratic in X_i. Their constant coefficients follow from shell 0.
# The other coefficients follow from shells 1 and 2, using b1=Q*(y+1).
h1, h2 = (k-y)/k, (k-z)/k
X = sp.symbols("X")
C = h2*Q*(y-z)/((Q+1)*(y+1))
V = 1-h2*X+C*X*(X-1)
assert sp.factor(V.subs(X,1+1/Q) -
                 (1-h2-h2*(z+1)/(Q*(y+1)))) == 0

# Take expectations with shell weights k_i/|X|. Orthogonality gives
# E[1-h1*X]=E[V]=0, and 1/m1=E[(1-h1*X)^2].
EX = 1/h1
EX2 = sp.factor(EX+(h2*EX-1)/C)
var = sp.factor(1-2*h1*EX+h1**2*EX2)
D = (Q+1)*(k-y)*(y+1)-Q*y*(k-z)
assert sp.factor(var-D/(Q*k*(k-z))) == 0
# Eigenvalues of the proposed dual adjacency are m1*u_i. Thus their
# last gap is m1*h1/Q^(d-1), which must be an integer if realized.
Y = sp.symbols("Y", positive=True)  # Q^(d-2)
gap = sp.factor(h1/(Q*Y*var))
assert sp.factor(gap-(k-y)*(k-z)/(Y*D)) == 0
print("exact dual terminal spectral gap: (k-y)(k-z)/(Q^(d-2)*D)")
print("D =", D)

a, b, T = sp.symbols("alpha b T")  # b=classical last parameter
f = lambda T: (Q**2*Y/T-1)/(Q-1)*(b-a*(T-1)/(Q-1))-(T-1)/(Q-1)
N = (Q+1)*(Q-1-a)  # = Q*(Q+1)-c2, an integer
v = (Q+1)*((Q-1)*b+a)
assert sp.factor((Q+1)*(Q-1)*(f(1)-f(Q))-N-Q*Y*v) == 0
assert sp.factor((Q-1)*(f(1)-f(Q**2))-N-Y*v) == 0
assert sp.factor(f(T/Q)-f(T) -
                 (Q**2*Y/T*((Q-1)*b+a)+(T/Q)*(Q-1-a))/(Q-1)) == 0
print("coefficient of growing Q^(i-1) in theta_(i-1)-theta_i:",
      sp.factor((Q-1-a)/(Q-1)))

# For d>=4, alpha>=0: otherwise c2=(Q+1)(1+alpha) integral gives
# alpha<=-1/(Q+1), contradicting c4=[4]_Q*(1+alpha*[3]_Q)>0.
# Therefore a genuinely positive growing term means 0<N<=Q²-1<=Y.
# In fact N<Y. Pick p|Q with ord_p(N)<ord_p(Y), which must exist.
# At p, alpha=c2/(Q+1)-1 and b=k/[d]_Q have unit denominators.
# The two congruences above give
#    ord_p(k-y)=ord_p(k-z)=ord_p(N).
# y,z are integers: rational eigenvalues of an integral adjacency.
# D is an integer combination of k-y and k-z, so ord_p(D)>=ord_p(N).
# The exact dual gap consequently has NEGATIVE p-valuation. This
# excludes every positive-growing classical formal dual for d>=4.
# For N<=0 the gaps are decreasing, so the scores cannot strictly drop.
print("necessary divisibility for positive growth: Q^(d-2) | N;",
      "impossible since 0 < N <= Q^2-1")

def audit(name, Q, d, alpha, b):
    J = lambda i: (Q**i-1)//(Q-1)
    bs = [(J(d)-J(i))*(b-alpha*J(i)) for i in range(d)]+[0]
    cs = [0]+[J(i)*(1+alpha*J(i-1)) for i in range(1,d+1)]
    eig = [J(d-i)*(b-alpha*J(i))-J(i) for i in range(d+1)]
    assert all(x>y for x,y in zip(eig,eig[1:]))
    k,y,z = eig[:3]
    assert bs[1]==Q*(y+1)
    shell=[1]
    for i in range(d):
        size,rem=divmod(shell[-1]*bs[i],cs[i+1])
        assert rem==0
        shell.append(size)
    U=[]
    for th in eig:
        row=[F(1),F(th,k)]
        for i in range(1,d):
            row.append(((th-k+bs[i]+cs[i])*row[-1]-cs[i]*row[-2])/bs[i])
        assert (th-k+cs[d])*row[-1]==cs[d]*row[-2]
        U.append(row)
    for j in range(d+1):
        nbr={h for h in range(d+1) if h!=j and
             sum(n*x*y*z for n,x,y,z in zip(shell,U[1],U[j],U[h]))}
        assert nbr=={h for h in (j-1,j+1) if 0<=h<=d}
    m=F(sum(shell))/sum(n*u*u for n,u in zip(shell,U[1]))
    dual=[m*u for u in U[1]]
    assert all(x>y for x,y in zip(dual,dual[1:]))
    observed=dual[-2]-dual[-1]
    DD=(Q+1)*(k-y)*(y+1)-Q*y*(k-z)
    assert observed==F((k-y)*(k-z),Q**(d-2)*DD)
    R=[F(i*i*(k-y),k-eig[i]) for i in range(1,d+1)]
    n=Q*(Q+1)-cs[2]
    if n>0:
        assert n<Q**(d-2) and gcd(observed.denominator,Q)>1
    else:
        assert all(x<y for x,y in zip(R,R[1:]))
    print(name,"Q,d,N:",Q,d,n,"dual gap:",observed,
          "formal dual argmax:",R.index(max(R))+1)

audit("split dual polar",2,13,0,1)
audit("symplectic dual polar",2,21,0,2)
audit("unitary dual polar",4,9,0,2)
audit("bilinear forms, 7 x 9 over F3",3,7,2,3**9-1)
audit("Grassmann J_2(15,7)",2,7,2,2*(2**8-1))
```
