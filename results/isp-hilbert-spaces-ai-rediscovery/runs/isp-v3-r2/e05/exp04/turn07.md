```python
from fractions import Fraction as F
from math import comb, ceil

# Certify a uniform upper bound, not a finite-section extrapolation.
# For dyadic-block harmonic d_j = 2^-floor(log2(j+1)), put
# V_h = sum_{j<h} d_j B_j, S_h = sum_{j<h} d_j, s_h = S_h-1,
# Q_h = V_h-s_h I. Then x_h = Q_h e0 and x = lim x_h.
#
# ||B_j|| <= 2 sum_n 4^-n < 3 by the defining recursion.
# On a pair (u,v), the D contribution to the numerical range is
# <u+v,u-v>, of modulus <= ||u||^2+||v||^2 by the parallelogram law.
# The carry contributes at most 3 c_j ||u|| ||v||. Thus w(B_j)<=1+3c_j/2.
# For h>=2 and N=B0+B1/2, the scalar s_h dominates the numerical radius
# of V_h-N by at least S_2-1-(3/2)sum_{j>=2}c_j >= 1/2-2c_2.
alpha = F(1, 2) - 2*F(1, 4)**4
assert alpha == F(63, 128)

# Therefore alpha ||y|| <= ||Q_h y|| + ||N y||. Iterate on N^i y
# using commutativity. If R_i bounds ||N^i||/alpha^i and R_n<1, then
# ||y|| <= C ||Q_h y||, C = sum_{i<n}R_i / (alpha (1-R_n)).
# B0^(2^j)=2^(-j*2^j) B_j and N=B0+2 B0^2.
def power_bound(m):
    return F(3**m.bit_count(), 2**sum(j*(1 << j)
             for j in range(m.bit_length()) if (m >> j) & 1))

def ratio(n):
    return sum(comb(n,l)*2**l*power_bound(n+l)
               for l in range(n+1))/alpha**n

n = next(n for n in range(1,65) if ratio(n) <= F(1,2))
C = ceil(sum(ratio(i) for i in range(n)) / (alpha*(1-ratio(n))))
print("coercivity certificate: n =", n, "R_n <=", F(ceil(10**6*ratio(n)),10**6),
      "uniform ||y||/||Q_h y|| bound =", C)

# Construct an actual polynomial of controlled degree. For h>=3, S_h/s_h<=2.
# Set k=512h. In each multinomial term of V_h^k, divide each bit exponent
# into blocks of 256 and a remainder. Fewer than 256h factors remain, so
# at least k/2 factors are covered. B_j^256 = 256^(-256*2^j) B_(j+8).
# Hence each operator monomial has norm <= 3^k * 256^(-k/2).
# The multinomial weights sum to S_h^k. Thus ||(V_h/s_h)^k|| <= (3/8)^k.
assert F(3*2,16) == F(3,8)
# p(T) = -sum_{i<k}(V_h/s_h)^i / s_h has degree <= (k-1)2^(h-1),
# and p(T)Q_h = I-(V_h/s_h)^k. Applying coercivity to p(T)y shows
# ||p(T)|| <= C(1+2^-k), without estimating any unregularized minimizer.
# For h=2^v-1 the squared norm of x-x_h is exactly 2^(1-v), by blocks.
# We bound 2^-k by 2^-v, and use odd v for a rational square root.
for target in [F(1,10), F(1,100), F(1,1000)]:
    for v in range(3,201,2):
        h = 2**v-1
        k = 512*h
        eta = F(1,2**v)
        tail_norm = F(1,2**((v-1)//2))
        U = (eta + C*(1+eta)*tail_norm)**2
        if U < target:
            H = h + (k-1).bit_length()
            # deg p <= (k-1)2^(h-1) <= 2^(H-1)-1.
            print("squared Gram gap <", target, "at degree 2^E-1 with E =",
                  H-1, "(v =", v, ")")
            break
    else:
        raise AssertionError("target not certified")
```
