```python
import sympy as s

q, u, y = s.symbols("q u y")
# y=m-1; the preceding incidence inversion gave (a,b,c)=(Ay,L+By,K+Cy).
A = (q-1)**3*(q+1)**2*(q**2+1)*(q**2+q+1)
B = 2*q**8 + 4*q**7 + 2*q**6 - 4*q**4 - 3*q**3 - 2*q**2 + 3
L = s.expand(B + q**9-q**8-3*q**7-2*q**6-2*q**5+3*q**4+3*q**3+3*q**2-3)
C = q**6+2*q**5+2*q**4+q**3-1
K = s.expand(C + q**8+q**7-q**4-q**3-q**2+1)
b, c = L+B*y, K+C*y
T = s.expand(B*K-2*L*C)
gap = s.expand(L*(B*K-L*C)-2*A*K**2)
assert s.expand(K**2*(b**2-8*A*y*c) - (T*y-L*K)**2 - 4*y*c*gap) == 0

def certificate(label, f, start=2, step=1):
    f = s.factor(f)
    print(label, "factorization:", f)
    coeffs = s.Poly(f.subs(q,start+step*u),u).all_coeffs()
    print("  shifted coefficients: degree", len(coeffs)-1, "min", min(coeffs),
          "max", max(coeffs), "number nonpositive", sum(int(z<=0) for z in map(int,coeffs)))

for name,v in (("L",L),("K",K),("T",T),("gap",gap)):
    certificate(name,v)

# The continuous collision ratio R=(L+By)^2/(4Ay(K+Cy)) decreases
# before y*=LK/T and increases afterwards. Identify the integer optimum
# for odd q by bracketing y* between (q-1)/2 and (q+1)/2, then comparing.
lo, hi = (q-1)/2, (q+1)/2
certificate("2T(y*-lo)", 2*L*K-(q-1)*T,3,2)
certificate("2T(hi-y*)", (q+1)*T-2*L*K,3,2)
def num(z):
    return (L+B*z)**2
def den(z):
    return z*(K+C*z)
comparison = s.expand(16*(num(lo)*den(hi)-num(hi)*den(lo)))
certificate("sign of R(lo)-R(hi)",comparison,3,2)
print("continuous optimum y* minus q/2:", s.series(L*K/T-q/2,q,s.oo,2))
print("R at upper integer candidate:",s.series(num(hi)/(4*A*den(hi)),q,s.oo,2))
```
