```python
import sympy as S
from itertools import combinations

a,b,c,k,s,t = S.symbols("a b c k s t", integer=True)
N = a+b+c
M = a*b+1
V = c+a*(b+1)**2+b*(a+1)**2
assert S.expand(M*(N+3)-V-(3+a*b*(c-1))) == 0
assert S.expand(N**2-4*M-((a-b)**2+c*(2*a+2*b+c)-4)) == 0

N = k+2
u,v = k-s,k-t
M = u+v+3
V = k+3*u+5*v+(u+1)**2+(v+1)**2
slack = s*u+(t-2)*v+2*k+13
assert S.expand(M*(N+3)-V-slack) == 0
assert S.expand(N**2-4*M-((k-2)**2+4*(s+t-3))) == 0
print("Degree-square slacks M(N+3)-V:",
      "3+ab(c-1);", "s(k-s)+(t-2)(k-t)+2k+13")
print("Spectral slacks N^2-4M:",
      "(a-b)^2+c(2a+2b+c)-4;", "(k-2)^2+4(s+t-3)")

# Near-clique slices: all missing and marked edges have endpoints in h
# exceptional vertices. Every other vertex is universal within H.
N,x,y,z,A,B = S.symbols("N x y z A B")
for family,h,missing,marks in [
    (1,3,{(0,1)},{(0,2)}),                 # a=b=1, c=N-2
    (2,5,{(0,1),(0,2)},{(0,3),(1,4)})    # gateways 0,1; core k,1,2 at 2,3,4
]:
    C = S.zeros(h)
    for i,j in missing | marks:
        C[i,j] = C[j,i] = 1
    T = x*S.eye(h)+C
    # Characteristic polynomial of odd A+I = J-C on the exceptional
    # vertices and the ordinary constant cell, by the determinant lemma.
    Q = T.det()
    p = S.Poly((x-N+h)*Q-x*sum(T.adjugate()), x, N)
    scaled = sum(co*z**i*y**(h+1-i-j) for (i,j),co in p.terms())
    expansion = S.series(scaled.subs(z,1-A*y**2+B*y**3), y, 0, 4)
    coeff = expansion.removeO().expand()
    sol = S.solve([coeff.coeff(y,2),coeff.coeff(y,3)], [A,B],dict=True)[0]

    # D_i=N-l_i. Expand the exact sum N-R of squared endpoint
    # differences, using y=1/N and factoring out sqrt(y) from each weight.
    l = [1+sum(i in e for e in missing)-sum(i in e for e in marks)
         for i in range(h)]
    w = [S.series((1-j*y)**(-S.Rational(1,2)),y,0,3).removeO()
         for j in l+[1]]
    loss = (1-h*y)*sum((w[i]-w[h])**2 for i in range(h))
    loss += y*sum((1+int(e in marks))*(w[e[0]]-w[e[1]])**2
                  for e in combinations(range(h),2) if e not in missing)
    loss2 = S.expand(loss).coeff(y,2)
    assert coeff.coeff(y,0) == coeff.coeff(y,1) == 0
    assert S.diff(scaled,z).subs({z:1,y:0}) == 1
    print("family",family,"odd quotient polynomial:",S.factor(p.as_expr()))
    print("theta=N-A/N+B/N^2+O(N^-3):",sol,"; N-R coefficient:",loss2)
    print("gap through N^-2:",sol[A]/N-(sol[B]+loss2)/N**2)
```
