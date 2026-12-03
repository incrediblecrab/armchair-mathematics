```python
import sympy as sp

q, t = sp.symbols("q t")
# Test cycle type (4,1,1). A fixed point is (j,j,j,j,a,b).
# The singleton-pair bound gives 4j >= k. For each j, count splits
# a+b=ks-4j and exclude a or b > k(s-2); these exclusions are disjoint.
def fixed(k, r):
    s = 4*q + r
    L, U, V = (k+3)//4, k*q + (k*r)//4, k//2
    return sp.expand((U-L+1)*(k*s+1-2*(U+L))
                     - 2*(V-L+1)*(2*k-2*(V+L)))

for r in range(4):
    N = [fixed(k, r) for k in range(20)]
    for v in (1, 2):
        s = 4*v + r
        for k in range(12):
            direct = sum(1 for j in range(k*s//4+1)
                         for a in range(k*(s-2)+1)
                         if 0 <= k*s-4*j-a <= k*(s-2) and 4*j >= k)
            assert direct == N[k].subs(q, v)
    # Three cycles: fixed Ehrhart dimension 2, period dividing 4.
    H = sp.expand(sum(t**k * sum((-1)**i * sp.binomial(3,i)*N[k-4*i]
                                  for i in range(min(3,k//4)+1))
                      for k in range(20)))
    assert sp.degree(H,t) < 12
    phi = sp.cancel(H*(1-t)**2*(1-t**4)/(1-t**4)**3)
    num, den = sp.fraction(phi)
    print("s=4q+%d:" % r, "denominator =", sp.factor(den),
          "numerator mod (t^2+1) =", sp.factor(sp.rem(num, t**2+1, t)))
    det = [1,-2,1,0,-1,2,-1]
    print("  coefficients in degrees 6..9:",
          [sp.factor(sum(d*N[k-i] for i,d in enumerate(det))) for k in range(6,10)])
```
