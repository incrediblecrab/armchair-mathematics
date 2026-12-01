```python
from math import comb
import sympy as s

x = s.symbols("x")
one = s.Poly(1, x, domain=s.ZZ)
zero = one - one
geom = [zero]
for j in range(17):
    geom.append(geom[-1] * s.Poly(x, x) + one)

# Propositions 4.6 and 4.7, using only lower-flat multiplicities.
def interval(rank, proper):
    F = H = zero
    for k, count, lower_F in proper:
        gap = rank - k
        term = lower_F.mul_ground((-1)**(gap+1) * count)
        F += term * geom[gap+1]
        H += term * geom[gap]
    return F, H

def gamma(H, d):
    rem = H
    a = []
    for j in range(d//2 + 1):
        a.append(rem.nth(j))
        rem -= s.Poly(x**j * (1+x)**(d-2*j), x).mul_ground(a[-1])
    assert rem.is_zero
    return a

boolean = [(one, one)]
for k in range(1, 17):
    boolean.append(interval(k, [(i, comb(k,i), boolean[i][0]) for i in range(k)]))

leg = {}
for j in range(1, 15):
    lower = [(i, comb(j,i)*2**i, boolean[i][0]) for i in range(j+1)]
    lower += [(i+1, comb(j,i), leg[i]) for i in range(1,j)]
    leg[j] = interval(j+1, lower)[0]

def variations(values):
    signs = [s.sign(u) for u in values if u]
    return sum(a != b for a,b in zip(signs, signs[1:]))

for r in range(7, 17):
    d, L = r-1, 2**(r-1)
    odd_F = interval(d, [(k, comb(r,k), boolean[k][0]) for k in range(d)])[0]
    lower = [(k, comb(r,k)*2**k, boolean[k][0]) for k in range(d)]
    lower += [(j+1, comb(r,j), leg[j]) for j in range(1,d)]
    def chow(m):
        return interval(r, lower + [(d,L-m,odd_F),(d,r*m,boolean[d][0])])[1]
    H = chow(0)
    A = chow(1) - H
    assert A == boolean[r][1] and chow(L) == H + A.mul_ground(L)
    p, q = gamma(H,d), gamma(A,d)
    g = len(q)-1
    Q = s.Poly.from_list(q[::-1], x, domain=s.ZZ)
    st = Q.sturm()
    V = (variations([(-1)**z.degree()*z.LC() for z in st]),
         variations([z.eval(0) for z in st]))
    assert V == (g,0) and Q.sqf_part().degree() == g

    # Coefficient matrix of (Q(u)P(v)-P(u)Q(v))/(u-v), P=G_0.
    # In the evaluation basis at the roots alpha of Q this is diagonal,
    # with entries Q'(alpha)P(alpha). Sylvester's criterion tests their signs.
    B = s.zeros(g)
    for i in range(1,g+1):
        for j in range(i):
            c = q[i]*p[j]-p[i]*q[j]
            for k in range(i-j):
                B[i-1-k,j+k] += c
    assert B == B.T
    minors = [s.sign(B[:i,:i].det(method="bareiss")) for i in range(1,g+1)]
    print("r",r,"independent G0",list(map(int,p)),"Eulerian Sturm",V,
          "Bezout leading-minor signs",minors,flush=True)
```
