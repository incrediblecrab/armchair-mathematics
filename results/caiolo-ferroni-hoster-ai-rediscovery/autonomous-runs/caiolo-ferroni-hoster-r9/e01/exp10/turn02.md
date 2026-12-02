```python
from math import factorial
from sympy import Poly, QQ, Rational, symbols
from sympy.polys.rings import ring

# Independent computation from Definitions 2.4, 2.8 and 3.1.
R, u, v = ring("u,v", QQ)
m, q = 4 + u, 3 + v
states = [(0, 0)] + [(r-h, h) for r in range(1, 6)
                      for h in range(3) if r-h >= 1] + [None]
rank = [sum(s) if s is not None else 6 for s in states]
n = len(states)

# Z[i,j] sums zeta over all upper flats of type j for one lower flat of type i.
Z = [[R.zero for j in states] for i in states]
for i in range(n):
    Z[i][i] = R.one
    for j in range(i+1, n):
        if states[j] is None:
            Z[i][j] = R.one
            continue
        k, a = states[i]
        l, b = states[j]
        if l < k or b < a:
            continue
        d = l-k
        c = R.one * QQ(1, factorial(d))
        for z in range(d):
            c *= m-k-z
        Z[i][j] = c * (q+1 if (a,b) == (0,1) else 1) * q**((2-b)*d)

M = [[R.zero for j in states] for i in states]
for i in reversed(range(n)):
    M[i][i] = R.one
    for j in range(i+1, n):
        M[i][j] = -sum((Z[i][k]*M[k][j] for k in range(i+1,j+1)), R.zero)

def dual_at(x):
    H = [R.zero for _ in states]
    H[-1] = R.one
    for i in reversed(range(n-1)):
        for j in range(i+1, n):
            # chi^rev = mu^rev * zeta. Then sign-twist and reduce off diagonal.
            rev = sum((x**(rank[k]-rank[i]) * M[i][k] * Z[k][j]
                       for k in range(i,j+1)), R.zero)
            H[i] += rev * QQ((-1)**(rank[j]-rank[i]), x-1) * H[j]
    return H[0]

A = dual_at(0)
hm, hp = dual_at(-2), dual_at(2)
B = (hp + 3*hm - 240*A) * QQ(1,60)
C = (2*B - hm - A) * QQ(1,4)
assert dual_at(3) == 4**5*A + 3*4**3*B + 9*4*C
D = B**2 - 4*A*C
for name, P in zip(("gamma0","gamma1","gamma2","discriminant"), (A,B,C,D)):
    print(name, "shifted constant", P.get((0,0),0), "positive coefficients",
          sum(c > 0 for c in P.values()), "negative coefficients",
          sum(c < 0 for c in P.values()))
print("D: (u degree, number of nonzero v coefficients, min over degrees v=0..20)")
for i in range(11):
    row = [D.get((i,j),0) for j in range(21)]
    print(i, sum(c != 0 for c in row), str(min(row)))

U = symbols("U")
for Q in [3,4,5,7,8,9,16,31,64,257,1024]:
    Du = Poly.from_dict({(i,): sum(D.get((i,j),0)*(Q-3)**j for j in range(21))
                         for i in range(11)}, U, domain=QQ)
    isolators = Du.intervals(inf=0, eps=Rational(1,100))
    print("q =", Q, "sign at m=4", "+" if Du.eval(0)>0 else "-",
          "root isolators for u=m-4 >= 0:", isolators)
```
