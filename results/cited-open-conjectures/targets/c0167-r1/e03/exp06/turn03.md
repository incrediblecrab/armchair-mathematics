```python
import sympy as S

k, x, s = S.symbols("k x s")
def positive_on_tail(expr):
    num, den = S.cancel(expr.subs(k, 32+s)).as_numer_denom()
    for f in (num, den):
        p = S.Poly(f, s)
        assert p.TC() > 0 and all(v >= 0 for v in p.all_coeffs()), p
    return True

# k=b, the middle hub degree. For d=a-b <= 8, the loss from
# half-edge charging on big-big edges is at most E:
# internal clique differences <= 1/(b-1)^(3/2) (use a for its clique);
# across the a,b matching the differences are <= d/(2*b^(3/2)).
E = k/(2*(k-1)**2) + 8/k**2
for name, expr in [
    ("E < 1/b", 1/k-E),
    ("2/(b-c-1) < 3/b for c <= 9", 3/k-2/(k-10)),
    ("gap positive for c>=2 or d>=1", S.Rational(1,3)-4/k),
    # For c=1,d=0 the singleton has degree j=1 or 2. Its edges
    # pay >= sqrt(j/(b+1)) minus big-end charges <= j/(2b).
    ("1/sqrt(b+1) > 5/b", k**2-25*(k+1)),
]:
    print(name, positive_on_tail(expr))

# Closest finite tuple extended to all k: one matching edge between
# two k-cliques, plus a pendant on an unmatched vertex of the second.
# Exact equitable quotient of A+I; omitted eigenvalues are zero.
B = S.Matrix([[k-1,1,0,0,0,0],
              [k-1,1,1,0,0,0],
              [0,1,1,1,k-2,0],
              [0,0,1,1,k-2,1],
              [0,0,1,1,k-2,0],
              [0,0,0,1,0,1]])
P = B.charpoly(x).as_expr()
print("Characteristic polynomial of quotient, k=31:",
      S.factor(P.subs(k,31)))
print("Characteristic polynomial, collected in k:", S.collect(P,k))

# The clique-constant plane gives theta >= k-1/k. The third
# eigenvalue of A+I is <=3 by the clique perturbation; the first is
# >k. Thus a negative determinant at an x in (3,k) puts x above theta.
U = k-1/k+2/k**2
print("theta < k-1/k+2/k^2 for k>=32:",
      positive_on_tail(-P.subs(x,U)))

y = S.symbols("y", positive=True)
# y=1/sqrt(k); exact edge classes minus k:
R_minus_k = -3+y**2/(1-y**2)+2*y**2+(3-5*y**2)/S.sqrt(1-y**2)+y
print("R-k:", S.series(R_minus_k,y,0,6))
```
