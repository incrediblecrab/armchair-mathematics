```python
from fractions import Fraction as Q
import sympy as s

# Test a sharper exclusion using the discriminant of the monic factor itself.
# D=2d is its lift degree; M(f)<=sqrt(20)/2=sqrt(5), since the
# complementary integral factor of the cleared polynomial has leading term 2.
# Reflect each exterior root alpha to z=1/conj(alpha); otherwise z=alpha.
# For gamma+1/gamma=-1/2, prod|1-z*conj(gamma)|=2^-d/M(f).
# Distinct reflected points are NOT assumed.

v, b, u = s.symbols("v b u", real=True)
# v=Re(w), b=|w|^2, |w|<=1. Smoothing |1-w|/|1-a*w| costs
# at most 2/(1+a); check the identity certifying this inequality.
a = s.symbols("a", positive=True)
diff = 4*(1-2*a*v+a*a*b)-(1+a)**2*(1-2*v+b)
assert s.expand(diff-(1-a)*((3*a+1)*(1-b)+2*(1-a)*(1+v))) == 0

def logbounds(x, N=30):
    x = Q(x)
    assert x >= 1
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(N))
    return lo, lo + 2*z**(2*N+1)/((2*N+1)*(1-z*z))

l2, u2 = logbounds(2)
P = 2**16
assert Q(69,100) < l2 < u2 < Q(7,10)
assert logbounds(5)[1] + Q(1,2) < Q(22,10)
assert l2/2 - logbounds(Q(25,24))[1] > Q(3,10)

# Separation for p>=P: if |z-gamma|<=6/p and |z|<=1, then
# |z|^-p <= exp(6/(1-6/p)) < 512. Consequently
# |2t+1| <= 24/(p-6), |2L_p(t)+1| <= 2*(512+1)+1,
# contradicting their product being 1.
assert 6/(1-Q(6,P)) < 9*l2
assert Q(24, P-6)*(2*(512+1)+1) < 1

# Energy E=sum_{k>=1} a^k |sum_i z_i^k|^2/k, a=1-1/(4p).
# For distinct original roots, |1-z_i*conj(z_j)| bounds from below
# |alpha_i-alpha_j| / (max(1,|alpha_i|)*max(1,|alpha_j|)).
# Multiplying uses |disc(f)|>=1; smoothing and the D diagonal terms give
# E/D <= log(4p)+2log M(f)+(D-1)log(2/(1+a)) < log(4p)+2.2.
# Cauchy-Schwarz for -sum_i log|1-a*z_i*conj(gamma)| costs
# sum a^k cos^2(k arg gamma)/k <= log(4p)/2, since Re(gamma^2)=-7/8.
# Undoing smoothing costs at most D log(25/24) by the separation.
# Hence d < (25/9)*log(4p)*(log(4p)+2.2).
assert 2*Q(-1,4)**2-1 == Q(-7,8)

# Exterior radial bound: r>=2 would give r^p<=1+(r^2+1)/(2*(r-1)^2)<=7/2.
# For 1<r<2, r^p <= 1+4*r^2/(sqrt(15)*(r-1)), decreasing RHS.
# At r0=(p/8)^(1/p), r0<1.01 and r0-1>=log(p/8)/p.
# The resulting RHS is already <p/8. log(p/8)/p decreases for p>=P.
assert 13*u2/P < logbounds(Q(101,100))[0]
assert Q(387,100)**2 < 15
assert Q(1,P)+4*Q(101,100)**2/(Q(387,100)*13*l2) < Q(1,8)

# Dimitrov's house bound applied to a noncyclotomic irreducible factor
# of f gives r>=2^(1/(4D)). Thus d > p/(8*log_2(p/8)).
# Compare on the whole dyadic interval, not just at its left endpoint.
def lower(j):
    return Q(2**j, 8*(j-2))

def upper(j):
    L = (j+3)*Q(7,10)
    return Q(25,9)*L*(L+Q(22,10))

for j in (15, 16, 17, 18):
    print("j, dyadic lower and upper degree bounds:", j, lower(j), upper(j))
assert lower(16) > upper(16)
j = s.symbols("j")
U = lambda i: (i+3)*(7*(i+3)+22)
delta = s.expand((2*(j-2)*U(j)-(j-1)*U(j+1)).subs(j,16+u))
print("one-step ratio monotonicity polynomial:", delta)
assert all(c>0 for c in s.Poly(delta,u).all_coeffs())

# The separation also works at smaller cutoffs. With no dyadic rounding,
# test an improved cutoff using only exact rational log enclosures.
# For p>=B, upper/lower is proportional to
# log(4p)*(log(4p)+2.2)*log(p/8)/p, decreasing when log(p/8)>3.
def log_big(x):
    x=Q(x)
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if 2**e>x:
        e-=1
    lo,hi=logbounds(x/2**e)
    return e*l2+lo,e*u2+hi

for B in (45000,48000,50000,52000,55000):
    L=log_big(4*B)[1]
    lo8,hi8=log_big(Q(B,8))
    # For these B, use r^p < p/7 instead if the p/8 bound fails.
    passing=[]
    for c in (7,8):
        lo,hi=log_big(Q(B,c))
        if (hi/B >= logbounds(Q(101,100))[0] or
            Q(1,B)+4*Q(101,100)**2/(Q(387,100)*lo) >= Q(1,c)):
            continue
        dl=B*l2/(8*hi)
        du=Q(25,9)*L*(L+Q(22,10))
        if (dl>du and lo>3 and 6/(1-Q(6,B))<9*l2
                and Q(24,B-6)*1027<1):
            passing.append((c,dl.numerator//dl.denominator,
                            -(-du.numerator//du.denominator)))
    print("cutoff, valid (radial divisor, floor lower, ceil upper):", B,passing)
```
