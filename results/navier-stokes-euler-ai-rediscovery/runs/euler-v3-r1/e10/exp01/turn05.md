```python
import sympy as s
m = s.symbols('m')
S = 1-m*m
P = lambda j: s.legendre(j,m)
avg = lambda q: sum(v/(n[0]+1) for n,v in s.Poly(q,m).terms() if n[0]%2 == 0)
# A remote pressure r^d P_j contributes -grad p to u_t in an actuator.
# For the output multipole l, after integration by parts against r^a,
# h=(2f+rf')/6 can be replaced exactly by (1-a)f/6.
exponents = set()
for l in (2,4,6):
    k=-l-1
    Hrr=k*(k-1)*P(l)
    Hrt=-(k-1)*P(l).diff(m)
    Htt=k*P(l)+S*P(l).diff(m,2)-m*P(l).diff(m)
    for j in (2,4):
        for d in (j,-j-1):
            a=d-l-2
            h=s.Rational(1-a,6)
            # gradient (before its Euler minus sign)
            A=d*P(j)
            B=-P(j).diff(m)
            C=-2*avg(Hrr*P(2)*A+S*Hrt*(P(2)*B-h*P(2).diff(m)*A)
                     -S*Htt*h*P(2).diff(m)*B)
            if C:
                exponents.add(a)
                print(f'l={l}, j={j}, d={d}: {C} * integral(r^{a} f)')
print('moments to annihilate in each prototype:',sorted(exponents))
# Exact correction basis: dilates psi(r/c) of one smooth positive bump
# have moment c^(a+1)*I_a. Choose centers in a geometric progression:
# after row scaling the finite moment matrix is Vandermonde.
v=[s.Rational(11,10)**(a+1) for a in sorted(exponents)]
print('distinct Vandermonde nodes:',v, 'invertible:',len(set(v))==len(v))
# Whole actuator dilations u_R(x)=u(x/R): self u_t scales as 1/R,
# hence exact pressure-rate degree l scales as R^(-l-1).
print('dilation determinant',
      s.factor(s.Matrix([[s.Rational(R)**(-l-1) for R in (2,3,4)]
                          for l in (2,4,6)]).det()))
```
