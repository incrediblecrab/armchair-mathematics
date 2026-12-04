```python
import sympy as sp

# Close the d=9,10,11 gap using the radius-one ball before starting
# the recurrence. Here d is the peeled degree of b; all nonterminal
# vertices off the retained geodesic have degree >=5.
r = sp.sqrt
c = r(2)-1
u = 2-r(2)
v = 3-2*r(2)
g = 1+1/r(2)-2/r(5)
assert bool(g >= 3*(1/r(2)-1/r(5)))

def Lmax(d):
    return r(sp.Rational(d,5))+g/r(d)

def alpha(d):
    return v*Lmax(d)-c

# A violation with h>=1 requires h/2+c < u*L <= u*Lmax(d).
assert all(bool(u*Lmax(d) < sp.Rational(1,2)+c) for d in range(1,9))
assert bool(2*u*(1/r(5)+g/9) < sp.Rational(2,3))
print("Necessarily d>=9 and h < 2*sqrt(d)/3.")

# In a four-copy ring, 4W >= sqrt(2*m_B): use m_G <= lambda*R
# and lambda <= sqrt(2*m_G) with m_G=4*m_B. For q=1, m_B>=d
# and 2+h < (4/3)*sqrt(d), already a contradiction.
assert bool(r(2) > sp.Rational(4,3))

# Now q>=2. Write X=N(b) in the peeled block, D_x=deg(x), and
# M_i=# non-b edges induced by ball_i(b). At i=1 these are exactly
# the edges in X; their weights use ordinary D_x because s is not in X.
# Let F_1 be their weight. For each xy in X,
#   1-5/sqrt(D_x D_y) <= (1-sqrt(5/D_x))_+ + (1-sqrt(5/D_y))_+.
# Summing and using D_x*(1-sqrt(5/D_x))_+ <= (D_x-5)_+ gives
#   M_1 <= 5F_1 + sum_X (D_x-5)_+.
# All edges counted in sum_X(D_x-1) lie in ball_2; only edges of X
# are double counted. Thus M_2 >= sum_X(min(D_x,5)-1) - 5F_1.
# Outside P there are at most three exceptions to D_x>=5, all >=2.
# For b on P there are at most two, at worst degrees 1 and 2.
# Thus the sum is >=4d-9. Turn 5 gives F_1 < 1+alpha(d).
#
# Consequently M_2 >= 5d/2 for every d>=9: equivalently check
# (3/2)*sqrt(d) - (14-5c)/sqrt(d) > 5v*(1/sqrt(5)+g/d).
# LHS increases and RHS decreases, so d=9 is the worst case.
assert bool(14-5*c > 0)
margin = 4*9-9-5*(1+alpha(9))-sp.Rational(5,2)*9
assert bool(margin>0)
print("At d=9, M_2 >",sp.simplify(sp.Rational(45,2)+margin),
      "so M_2 >= 23. Uniformly M_2 >= 5d/2.")

# Induct M_i >= f_i*d, f_i=(5/2)*2^(i-2). The ball recurrence
# doubles M_i if sqrt(2*M_i) >= (3+d/M_i)*(i+alpha(d)).
# After normalization (i+alpha(d))/sqrt(d) decreases with d.
# For i>=3 it grows by a factor <sqrt(2) at each step in i,
# since alpha(d)>=-c. Therefore these two exact base tests suffice.
for i in [2,3]:
    f = sp.Rational(5,2)*2**(i-2)
    lhs = r(2*f)
    rhs = (3+1/f)*(i+alpha(9))/3
    assert bool(lhs>rhs)
    print("Doubling test", i, "certified:", bool(lhs>rhs))
assert bool((4-c)/(3-c)<r(2))

# At i=q, no folding of the original terminals is needed. The
# four-copy ring bound gives 4W >= sqrt(2*M_q) >= sqrt(2*f_q*d).
# This exceeds 2q+2sqrt(d)/3 for all q>=2: check q=2,d=9 after
# division by sqrt(d), then use growth factor <=4/3 on the RHS.
assert bool(r(5)>sp.Rational(4,3)+sp.Rational(2,3))
assert bool(sp.Rational(4,3)<r(2))
print("Contradiction for every q>=2 as well: 4W > 2q+h.")
print("Together with h=0 from the unmodified chain, the certificate")
print("excludes every even k>=4 and every orientation in this hypothesis.")
```
