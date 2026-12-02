```python
import sympy as S

m, r, p, H, K = S.symbols("m r p H K")
d = r*(r-1)/2
s = m*H - (m-1)
t = m*m*K - 2*m*H + (m-1)
G = 2*m*K + 1
u = r*s + d
w0 = r*t + d*G

# H and K stand for H_{m-1} and H^{(2)}_{m-1}.
def Dm(f):
    plus = f.xreplace({m: m+1, H: H+1/m, K: K+1/m**2})
    minus = f.xreplace({m: m-1, H: H-1/(m-1), K: K-1/(m-1)**2})
    return S.cancel(plus - 2*f + minus)

def Dr(f):
    return S.cancel(f.subs(r, r+1) - 2*f + f.subs(r, r-1))

def check(label, residual):
    residual = S.cancel(residual)
    assert residual == 0, (label, residual)
    print(label, "residual:", residual)

# At b=0, condensation subtracts products in the ratio m/(m-r).
# For their difference the normalized weights are A and -B.
A, B = m/r, (m-r)/r
z, v, P, Q = S.symbols("z v P Q")
check("condensation weights", A - B - 1)
check("second log derivative of difference",
      A*(P+z*z) - B*(Q+v*v) - (A*z-B*v)**2
      - (A*P-B*Q-A*B*(z-v)**2))

check("log slope recurrence", Dr(u) - A*Dm(u))
check("curvature recurrence residual before correction",
      Dr(w0) - A*Dm(w0) - A*B*Dm(u)**2 - (r-1)/(m-1))

# Write f_p(m)=1/binom(m-1,p). Check m Dm f_p = p f_{p+1}
# after dividing by f_p.
check("central difference of reciprocal binomial",
      m*((m-p)/m - 2 + (m-1)/(m-p-1)) - p*(p+1)/(m-p-1))

# Dr binom(r,p+2) = binom(r-1,p); normalize by the RHS.
check("central difference of binomial",
      ((r+1)*r - 2*r*(r-p-1) + (r-1-p)*(r-2-p))/((p+2)*(p+1)) - 1)

# E=sum_p 2 binom(r,p+2) f_p / (p(p+1)).
# In Dr(E) - (m/r)Dm(E), the p=1 term is (r-1)/(m-1).
# Check cancellation at every p>=2, normalized by binom(r-1,p).
check("all higher correction terms",
      2/(p*(p+1)) - (1/r)*(p-1)*2/((p-1)*p)*r/(p+1))
check("rank-one initial slope", u.subs(r, 1) - s)
check("rank-one initial curvature", w0.subs(r, 1) - t)

# For m=k^2+k-1>=5, H>=H_4>2 and H>=K. Also t<=s^2,
# since s is the sum and t the sum of squares of positive numbers.
check("positive decomposition of 4s-G",
      4*s-G - (2*m*(H-K)+2*m*(H-2)+3))
check("strict positive margin for r>=2",
      u**2-r*s**2-4*d*s - (r*(r-1)*s**2+(2*r-4)*d*s+d**2))
```
