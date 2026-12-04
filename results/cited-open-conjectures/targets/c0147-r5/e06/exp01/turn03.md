```python
import sympy as s
from itertools import combinations

q, A, M, a, m = s.symbols("q A M a m")  # A=q^a, M=q^m
def Q(h):
    p = s.Poly(h, a, m)
    assert p.total_degree() <= 1
    return A**p.coeff_monomial(a) * M**p.coeff_monomial(m) * q**p.coeff_monomial(1)

def B(h):
    return (1-Q(h))/(1-q)

def Bplus(h):
    h = s.sympify(h).expand()
    if not h.free_symbols and h < 0:
        return 0
    assert h.coeff(a) >= 0 and h.coeff(m) >= 0 and h.subs({a:2,m:2}) >= 0
    return B(h)

# Audit the reduction to six terms, symbolically for the whole family.
p = m+a
mu = (m+2*a+2, p, m, 0)
common = Q(a)*B(a+5)/(B(m+1)*B(a+3)*B(2*a+5)*B(m+2*a+7))
survive, vanish = [], []
for d in range(3):
    for u in range(3-d):
        for w in range(3-d-u):
            v = 2-d-u-w
            nu = tuple(mu[i]-h for i,h in enumerate((u,w,v)))
            # Horizontal branching from four to three variables at t=q^2.
            psi = s.prod(
                B(mu[i]-nu[j]+2*(j-i)+1)*B(nu[i]-mu[j+1]+2*(j-i)+1)
                /(B(nu[i]-nu[j]+2*(j-i)+1)*B(mu[i]-mu[j+1]+2*(j-i)+1))
                for i in range(3) for j in range(i,3))

            # Pieri against the (p+1)^3 rectangle gives the unique target
            # ((p+1)^d,p^(3-d)). Remove nu[2] columns of height three.
            r, b = nu[0]-nu[2], nu[1]-nu[2]
            eta = tuple(p+int(i<d)-nu[2] for i in range(3))+(0,)
            V = [eta[i]+3-i for i in range(4)]
            E = {(i,j): Q(V[j])*B(V[i]-V[j])*Bplus(V[i]+V[j]-b-2)
                 for i,j in combinations(range(4),2)}
            pf = E[0,1]*E[2,3]-E[0,2]*E[1,3]+E[0,3]*E[1,2]
            # In the two-row formula C'/C telescopes to
            # [r-b+3]/([r+3][r-b+1][b+1]).
            residual = s.factor(pf/(q*B(r+3)*B(r-b+1)*B(b+1)))
            if w:
                assert residual == 0
                vanish.append((d,u,w,v))
                continue

            # Compare the actual signed term to the summand of turn 1,
            # after dividing that summand by (1-q)^2.
            summand = ((-1)**d*q**(v+int(d==2))*B(1+int(d==1))*B(u+1)*B(v+1)
                       *B(m+1-v)*B(m+2*a+7-u)*B(2*a+5-u)*B(2*a+7+v)
                       /(B(2*a+7-u+v)*B(2*a+5-u+v)))
            assert s.factor((-1)**d*psi*residual/(common*summand)) == 1
            survive.append((d,u,w,v))

print("Exact termwise identities; tuples (d,u,w,v):")
print("surviving:", survive)
print("zero:", vanish)
# Locate all four denominator brackets in (1.1), even when their
# numerical exponents coincide. Cell coordinates are one-based.
cells = [(3,1,0), (1,p+1,0), (1,m+1,1), (1,1,2)]
exponents = [s.expand(mu[i-1]-j+2*(leg+1)) for i,j,leg in cells]
assert exponents == [m+1,a+3,2*a+5,m+2*a+7]
print("Distinct denominator cells (row,column,leg):", cells)
print("Their normalized (1.1) exponents:", exponents)
```
