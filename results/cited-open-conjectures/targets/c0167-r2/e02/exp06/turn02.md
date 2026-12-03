```python
import sympy as S

t,a,b,c,x = S.symbols("t a b c x", positive=True)
s = b+c
k = t+2*a
h = k-1
m = S.diag(t,t-s,b,c,a,a,a,a)
outside = S.diag(t,t-s,b,c)
X = S.diag(S.ones(1),S.ones(3))
Y = S.diag(S.ones(2),S.ones(2))
Z = S.Matrix([[1,1,0,0],[0,0,1,1],[1,0,1,0],[1,0,0,1]])
# Columns give orthonormal vertex vectors on the four inner halves,
# perpendicular to the constant vector on A union B.
V = S.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/(2*S.sqrt(a))
assert S.simplify(V.T*(a*S.eye(4))*V) == S.eye(3)
for sw in (False,True):
    E = S.ones(4)-Z if sw else Z
    F = a*E*V
    gram = S.simplify(F.T*outside*F)
    assert gram == S.diag(a*(2*t-s),a*b,a*c).applyfunc(S.expand) or \
           S.simplify(gram-S.diag(a*(2*t-s),a*b,a*c)) == S.zeros(3)
    C = X.row_join(E).col_join(E.T.row_join(Y))
    M = C*m  # quotient of adjacency plus identity
    delta = (M*S.ones(8,1)-k*S.ones(8,1)).applyfunc(S.expand)
    assert delta == (-1 if sw else 1)*S.Matrix([0,0,0,0,s,0,-c,-b])
    # Compress onto the normalized indicators of the two original cores.
    p = S.Matrix([1,0,0,0,0,0,1,1] if sw else [1,0,0,0,1,1,0,0])
    P = p.row_join(S.ones(8,1)-p)
    T = S.simplify(P.T*m*M*P/k)
    assert S.simplify(T-S.Matrix([[k,a*s/k],[a*s/k,k-2*a*s/k]])) == S.zeros(2)
    print("switched",sw,"degree deviations",list(delta),
          "restricted cross Gram diagonal",list(gram.diagonal()))

    # Small leaf example: compute R from every unordered cell pair.
    par = {t:3,a:1,b:2,c:1}
    sizes = [v.subs(par) for v in m.diagonal()]
    deg = [v.subs(par) for v in M*S.ones(8,1)-S.ones(8,1)]
    R = sum(S.binomial(v,2)/d for v,d in zip(sizes,deg))
    R += sum(C[i,j]*sizes[i]*sizes[j]/S.sqrt(deg[i]*deg[j])
             for i in range(8) for j in range(i))
    print("example exact R",S.expand(R))

# Upper spectral comparison polynomial from the codimension-one restriction.
f = S.expand((x-t)*(x-2*a)-a*(2*t-s))
print("spectral polynomial coefficients",S.Poly(f,x).all_coeffs())
print("at x=k-as/k, residual divided by (as/k)^2:",
      S.factor(f.subs(x,k-a*s/k)/(a*s/k)**2))
# Exact gap between the spectral loss bound and the Randic deficit bound,
# in units of as/[8k(k-1)].
print("gap factor",S.factor((a*s/k-5*a*s/(8*h))*8*k*h/(a*s)))
```
