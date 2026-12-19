```python
import sympy as sp
from itertools import combinations

q, Q, z, v, y = sp.symbols("q Q z v y", nonzero=True)
# Q=q^N; J(w)=[r]_q when w=q^r. Keep Q indeterminate to test all N.
def J(w):
    return (1-w)/(1-q)

def check(expr):
    assert sp.cancel(expr) == 0

D = (1-z)*(1-q*z)*(1-z/q)
# v=q^(n-2i). The coefficient of z^u in G is
# [u+1][n-2i-u+1]/[n-2i+1] throughout the required range 0<=u<=b-i.
G = ((1+q*q*v)/(1-z) - q/(1-q*z) - q*v/(1-z/q))/((1-q)*(1-q*v))
def R(v):
    return J(q**3*v)/(q*J(q*v))
check(D*G - (1-z*R(v)))

# In the Schur alternant at (1,q,z,qz), put the last two columns in
# rows k,l. After multiplication by (1-z)D, their z-degree is E_k+E_l-1.
def qexp(pair):
    return Q**pair[0]*q**pair[1]

def low_alternant(E, wanted):
    for k,l in combinations(range(4),2):
        a, c = E[k][0]+E[l][0], E[k][1]+E[l][1]-1
        if (k,l) == (2,3):
            assert (a,c) == wanted
        else:
            assert a >= 3 and 2*(a-3)+c > 0  # a*N+c > 3*N for every N>=2
    A,B,C,F = map(qexp,E)
    return sp.factor((B-A)*(F-C)/(q**2*(1-q)**2))

fl = low_alternant(((6,3),(6,2),(1,1),(0,0)), (1,0))
fm = low_alternant(((10,3),(3,2),(0,1),(0,0)), (0,0))
check(fl - Q**6*J(q*Q))
check(fm - Q**3*J(q*Q**7))

# Thus D*s_theta has constant forcing f_theta in z-degrees s,...,b,
# where s=N for lambda and s=0 for mu. Solve the resulting bidiagonal
# kernel recurrence after dividing by f_theta: y=q^(i-s), v=q^(n-2i).
def green(y,v):
    return J(q*y)*J(q**3*v*y)/(y*J(q**3*v))
check(green(1,v)-1)
check(green(y,v)-R(q**2*v)*green(y/q,q**2*v)-1)

# Quotient of the two kernel components removes the norm of P_mu.
# The resulting identity is in Q(q,Q), not a finite interpolation.
ratio = fl*green(Q**2,Q**7)/(fm*green(Q**3,Q**7))
proposed = (Q**4*J(q*Q)*J(q*Q**2)*J(q**3*Q**9)
            /(J(q*Q**7)*J(q*Q**3)*J(q**3*Q**10)))
check(ratio - proposed)
print("All-N kernel identity verified symbolically over Q(q,Q), Q=q^N.")
print("C/L = q^(4N)[N+1][2N+1][9N+3]/([7N+1][3N+1][10N+3]).")
print("Denominator cells (row,column): (1,3N+1), (2,1), (1,1).")
```
