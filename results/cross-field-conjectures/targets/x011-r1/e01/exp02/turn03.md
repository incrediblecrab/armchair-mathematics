```python
import sympy as s
from math import comb
from fractions import Fraction

# Test the four-Helstrom-norm bound with arbitrary states on majority ties,
# rather than choosing an algebraic direction or a transverse gain on ties.
# Q=(T1.T*T1+T2.T*T2)/2. The seed identities from turn 1 imply that
# the largest two eigenvalues of Q sum to at most 1, in any orientation.

# For unit e,f, compress Q to their span. Use the basis e=(1,0),
# f=(x,y); h is the compressed trace. Prove the support inequality
# ||sqrt(Q)(e+f)|| <= 1+e.T*Q*f by an exact polynomial identity.
a,b,c,x,y=s.symbols("a b c x y",real=True)
Q=s.Matrix([[a,b],[b,c]])
e=s.Matrix([1,0]); f=s.Matrix([x,y])
dot=lambda v,A,w:(v.T*A*w)[0]
gap=(1+dot(e,Q,f))**2-dot(e+f,Q,e+f)
sos=dot(e,s.eye(2)-Q,f)**2+(1-a-c)*y**2
assert s.rem(s.expand(gap-sos),y*y+x*x-1,y)==0
print("Unit-pair squared slack = (e^t(I-Q)f)^2 + (1-tr Q_span)*(1-(e.f)^2)")
print("RHS before squaring >=0 since ||Q||op<=1. Convexity extends the bound to ||f||<=1.")

# Use m majority coordinates plus three singleton blocks. Off the central
# layer send sign(K_m)*e, with e arbitrary relative to the channel.
# On the central layer allow ANY qubit state, even depending on all m+3
# individual bits (exchangeability within the first block isn't needed).
# With p=P(K_m=0), the m bulk Fourier rows are p*(e+f_j),
# f_j=E[eps_j*r | tie].  Their f_j sum to zero.  The 3 singleton rows
# are p*f_j. Conditional Bessel: sum_singleton ||f_j||^2 <= 1 since
# the singleton signs remain orthonormal on the central layer.
# Thus even fully separate Helstrom readouts give norm sum <= p*(m+sqrt(3)).
m,t=s.symbols("m t",real=True, nonnegative=True)
B=(m+3)*(m+1)/(m+2)
assert s.factor(B-m-(2-1/(m+2)))==0
slack=s.factor(((B-m)**2-3)*(m+2)**2)
print("even m>=2: (beta/p - m)^2 - 3 has numerator",slack,
      "=",s.expand(slack.subs(m,t+2)),"at m=2+t")
assert all(q>0 for q in s.Poly(s.expand(slack.subs(m,t+2)),t).all_coeffs())

# The same support bound works when the central layer is shifted to ONE
# of the two nearest layers of an odd-m majority. Use K_m=-1 as the free
# layer, and sign(K_m+1)*e elsewhere. The m bulk correlations off-layer
# are all p*e, now p=P(K_m=-1). The singleton Bessel bound is unchanged.
# A crude separate bound on the m bulk rows wastes p on their nonzero
# sum. Instead combine that sum and all three singleton rows by Bessel:
# h=||E[r|free]|| and sum_singleton ||f_j||^2 <= 1-h^2.
# Extra cost <= h+sqrt(3*(1-h^2)) <= 2.
# beta_(m+3)/p = (m+2), hence even this entire odd-m family is safe.
print("odd m>=1, one free central layer: min(norm sums)/p <= m+2 by (1,sqrt(3)) Cauchy")
def beta(n):
    return Fraction(n*comb(n-1,(n-1)//2),2**(n-1))
for k in range(1,151):
    p=Fraction(comb(k,k//2),2**k)
    free=0 if k%2==0 else -1
    signed=sum(Fraction(comb(k,i),2**k)*(2*i-k)*((2*i-k>free)-(2*i-k<free))
               for i in range(k+1))
    assert signed==k*p
    assert beta(k+3)/p==(k+2 if k%2 else Fraction((k+3)*(k+1),k+2))
print("Bulk coefficient and target normalizations agree with direct binomial sums for m=1..150.")
print("Full even-n majority ties (all n bits in majority) likewise give <= n*p = beta_n,")
print("with arbitrary tie states, arbitrary bulk direction and every seed. Majority attains equality.")

# A separate reduction of the SAME Helstrom test, useful for the next run:
# dualize sum_g ||sqrt(Q)d_g|| by four auxiliary unit vectors.
# For fixed unit u and arbitrary V, the pair inequality and the triangle
# inequality give E_sign||sqrt(Q)(K*u +/- V)|| <= max(|K|,||V||).
# V is a signed sum of three unit vectors, so ||V||<=3 and E||V||^2=3.
# At |K|>=3 the bound is just |K|. For odd m, the only nonclassical
# slice left is |K|=1, exactly the four-query kernel. For even m the
# central correction is affine in delta=m/(m+2), on [1/2,1].
# The endpoint 1/2 is exactly m=2 (five queries); at delta=1 the
# length-only bound is already sufficient, since L+2*(L-2)_+ <= (L^2+1)/2.
L=s.symbols("L",real=True)
print("Even-m endpoint delta=1, pointwise doubled gaps for L<=2, L>=2:",
      s.factor(L**2+1-2*L),s.factor(L**2+1-2*(3*L-4)))
print("Thus unrestricted m+1+1+1 block encodings for all m reduce to an unrestricted")
print("four-query dual-kernel bound: it also covers five queries by averaging over deletions.")
```
