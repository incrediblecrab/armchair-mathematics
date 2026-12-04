```python
# Bound the initial norm for a Lagrangian time-series step on R^3.
# Use W^(1,4) of the velocity gradient: unlike H^3, this needs no
# inverse power of the unspecified dilation-smoothing width.
import sympy as S
from fractions import Fraction as F
from math import comb

r = S.symbols("r")
D = lambda p: S.expand(r * S.diff(p, r))
fc = (2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13
fm = r**13*(r-1)**6*(2-r)**6
for c in [-12,-8,1]:
    fm = S.expand(D(fm)+c*fm)
psi = r**4*(r-1)**4*(2-r)**4
N = 64

def bern_bounds(g, den):
    # Bound |g| in each bin by Bernstein convex hull for r^den*g,
    # divided by the bin's lower endpoint to power den.
    p = S.Poly(S.cancel(g*r**den),r).shift(1)
    n = p.degree()
    co = [F(p.nth(k)) for k in range(n+1)]
    b = [sum(co[k]*F(comb(i,k),comb(n,k)) for k in range(i+1))
         for i in range(n+1)]
    pieces = [b]
    while len(pieces) < N:
        out = []
        for u in pieces:
            levels = [u]
            while len(levels[-1]) > 1:
                z = levels[-1]
                levels.append([(a+b)/2 for a,b in zip(z,z[1:])])
            out.extend(([z[0] for z in levels], [z[-1] for z in reversed(levels)]))
        pieces = out
    return [max(map(abs,u))/F(N+i,N)**den for i,u in enumerate(pieces)]

def radial_bounds(g,den,n):
    cols = []
    for _ in range(n+1):
        cols.append(bern_bounds(g,den))
        g = D(g)
    return list(zip(*cols))

Bc = radial_bounds(fc,13,3)
Bm = radial_bounds(fm,0,3)
Bp = radial_bounds(psi,0,2)

# n=x/|x|, mu=n_z.  Meridional velocity is
# (-f/2 + (f-Df)*mu^2/2)*n + (f+Df/2)*mu*e_z.
# Swirl adds f*(e_z cross n) in the core, and
# psi*(d+e*mu^2)*(e_z cross n) in the outer shell.
# Thus every scalar term is g(r)*n^alpha, |alpha|<=3.
# d_k(r^-q*g*n^alpha) = r^(-q-1) times
# [(Dg-(q+|alpha|)*g)*n_k*n^alpha + alpha_k*g*n^(alpha-e_k)].
def shell_cost(R,amp,table,kind):
    G = H = 0
    for i,ds in enumerate(table):
        a,b = F(N+i,N),F(N+i+1,N)
        if kind == "pure_swirl":
            B0,B1,B2 = ds
        else:
            c = 3 if kind == "core" else 2
            B0,B1,B2 = [c*ds[j]+ds[j+1] for j in range(3)]
        grad = amp*(B1+6*B0)/(R*a)
        hess = amp*(B2+15*B1+42*B0)/(R*a)**2
        vol = F(16,3)*R**3*(b**3-a**3)  # 4*pi/3 < 16/3
        G += vol*grad**4
        H += vol*hess**4
    return G,H

# Unsmooth componentwise L^4 norms to power four. Interior unit ball
# is affine, so max component of gradient <=1 and Hessian there is 0.
# Interfaces have continuous first derivatives: no Hessian delta measures.
costs = [shell_cost(1,F(1),Bc,"core")]
costs[0] = costs[0][0]+F(16,3),costs[0][1]
for R,b in zip([3,9,27],[F(14,1000),F(47,1000),F(105,1000)]):
    costs.append(shell_cost(R,b,Bm,"meridional"))
# |d|+|e| < 7,240,000 by the previous coefficient enclosure.
costs.append(shell_cost(64,F(7240000),Bp,"pure_swirl"))

def ceil4(x):
    a,b = 0,1
    while b**4 < x: b *= 2
    while b-a > 1:
        m = (a+b)//2
        if m**4 < x: a = m
        else: b = m
    return b

# A dilation lambda with amplitude <=lambda incurs at most
# lambda^(3+4*(1-k)) in the fourth power for derivative order k>=1.
# Use Minkowski for each normalized positive smoothing average. The
# five smoothed supports stay disjoint, hence their fourth powers add.
fac = F(1001,1000)
assert (1+F(1,2**512))**3 < fac
print("per-support upper bounds (max_ij ||d_j u_i||4, max_ijk ||d_jk u_i||4):",
      [(ceil4(fac*g),ceil4(fac*h)) for g,h in costs])
G,H = [ceil4(fac*sum(z[k] for z in costs)) for k in [0,1]]
print("whole datum:",G,H)

# Algebra norm A(f)=4(c^-3||f||4 + c*sum_j||d_j f||4), length scale c^4.
# On the unit scale, averaging over a unit ball and integrating along radii
# bounds ||f||inf by (3/(4pi))^(1/4)||f||4 + (12pi)^(3/4)/(4pi)||grad f||4.
# Both constants are <2. Rescaling and Leibniz give A(fg)<=A(f)A(g).
L,c = min((36*(G/c**3+3*c*H),c) for c in [F(i,32) for i in range(1,257)])
L = -(-L.numerator//L.denominator)
print("c, upper bound on sum_ij A(d_j u_i):",c,L)

# Cauchy-invariant recursion: double Riesz transforms cost <=9 in A
# (each single transform has L^4 norm <=cot(pi/8)<3). Summing the
# nine reconstructed entries costs <=81 times the divergence plus
# curl norms. Incompressibility contributes quadratic minors and the
# cubic determinant; Cauchy invariants contribute quadratic curl.
# A positive coefficient majorant is y=L*t+162*y^2+81*y^3.
Y = F(1,512)
outer = F(1,800*L)
assert L*outer+162*Y**2+81*Y**3 <= Y
step = outer/2
print("majorant radius at least",outer,"; interior first step",step)
# If the matched jets hold, J=1+t+t^2+t^3+tail, with |tail|<=Y/16
# at half this radius. This encloses the *full* flow, not independent
# evolutions of the five shells.
loss = step**4/(1-step)+Y/16
print("first-step signed loss upper bound < 1/8000:", loss < F(1,8000))
```
