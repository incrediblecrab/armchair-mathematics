```python
import sympy as s
from fractions import Fraction as F

# Test the remaining antipodal case: nonbipartite, Q-first at theta_1,
# diameter >=5, beta>2. The argument includes irrational beta.
q, z, B = s.symbols("q z B", positive=True)  # z=q**d, B=beta
J = s.Matrix([[0,1],[1,0]])
M = s.Matrix([[B,-1],[1,0]])
assert J*M*J == M.inv()
# For an antipodal r-cover, u[d-i]=-u[i]/(r-1) for i=0,1,2.
# Hence the reflected gap sequence starts g1/(r-1),g2/(r-1).
# It obeys the same recurrence, so reflecting twice forces (r-1)^2=1.
# Thus r=2, g is symmetric, and its unnormalized gaps are
# H_i=q**(i-1)+q**(d-i). Now u_d=-1 fixes u_1.
u = (z-q**2)/(q*(z-1))
t = (z+q**3)/(q*(z+q))  # t=g2=H2/H1
print("symmetric antipodal u1, g2:",u,t)

# Why the local graph has exactly two eigenvalues on 1-perp:
# the antipodal permutation acts as +/-1 on each idempotent and flips
# the sign under Schur multiplication by E_first. Thus the tridiagonal
# Q-path has no loops, and E_first o E_last is proportional to E_penult.
# If U,V are the first and last Q-cosines, U_i*V_i is therefore itself
# a normalized cosine sequence. Center each neighbor Gram matrix by
# subtracting U_1^2 J or V_1^2 J (projection orthogonal to the base
# vertex). Their trace product vanishes, by (7) for U,V and U*V:
a,b,U,V,U2,V2 = s.symbols("a b U V U2 V2")
k = 1+a+b
rec = lambda x,y: 1+a*x+b*y-k*x*x
trace_per_neighbor = ((1-U**2)*(1-V**2)
                      +a*(U-U**2)*(V-V**2)+b*(U2-U**2)*(V2-V**2))
assert s.expand(trace_per_neighbor -
                (rec(U*V,U2*V2)-V**2*rec(U,U2)-U**2*rec(V,V2))) == 0
print("centered local Gram trace product: 0 from the three cosine equations")
# Both Gram matrices are PSD and nonzero (nonbipartite: |U|,|V|<1);
# both kill 1. On 1-perp each is affine in local adjacency, namely
# (1-U2)I+(U-U2)A_loc and its V analogue. Thus there are exactly two
# local roots, including ell=-(1-U2)/(U-U2)=-1-1/t. Both occur.

# Rational local root: eta=1/t is an integer (adjacency integrality);
# theta1=b1*t-1 is rational, hence (7) makes beta rational.
# Symmetric central-gap polynomials give eta=P_L(beta)/P_(L-1)(beta).
# Consequently beta is a root of a monic integer polynomial.
x,e = s.symbols("x e")
for odd in (False,True):
    P = [s.Integer(2) if odd else s.Integer(1), x if odd else x-1]
    for j in range(2,11):
        P.append(s.expand(x*P[-1]-P[-2]))
    for j in range(2,len(P)):
        f = s.Poly(P[j]-e*P[j-1],x)
        assert f.LC()==1 and f.degree()==j
    print("monic beta equation at L=3, odd diameter",odd,":",P[3]-e*P[2])
# Monicity holds in every degree by the recurrence. But beta-eta=H3/H2
# lies strictly between 0 and 1 for d>=5, impossible for integers.
H1,H2,H3 = 1+z/q, q+z/q**2, q**2+z/q**3
assert s.factor((q+1/q)*H2-H1-H3)==0
assert s.factor(H2-H3-(q-1)*(z/q**3-q))==0

# Irrational local root: the two local eigenvalues on 1-perp must be
# conjugates, with equal multiplicity (k-1)/2. Their sum -2a1/(k-1)
# is a rational algebraic integer strictly between -2 and 0, hence -1.
# Trace and trace-square now give the conference parameters below.
K,E = s.symbols("K E", positive=True)
ell,h = -1-E,E
a1,b1 = (K-1)/2,(K-1)/2
trace2 = s.factor(a1**2+(K-1)*(ell**2+h**2)/2-K*a1)
print("irrational branch local trace-square residual:",trace2)
assert s.factor(trace2-(K-1)*((2*E+1)**2-K)/4)==0
# E=eta=1/t. With k=(2eta+1)^2, theta1=b1/eta-1=2eta+1.
assert s.factor(((b1/E-1)/K).subs(K,(2*E+1)**2)-1/(2*E+1))==0
print("irrational branch forces u1 = t/(2+t), hence 2*u1 < t")

# In fact the symmetric profile forces the opposite inequality. At
# fixed q>1, u increases and t decreases with z=q**d; d=4 suffices.
du,dt = s.factor(s.diff(u,z)),s.factor(s.diff(t,z))
base = s.factor((2*u-t).subs(z,q**4))
print("du/dz =",du,"; dt/dz =",dt,"; (2*u-t) at d=4 =",base)
assert s.factor(base-q*(q-1)**2/((q**2+1)*(q**2-q+1)))==0
assert s.factor(du-(q**2-1)/(q*(z-1)**2))==0
assert s.factor(dt+(q**2-1)/(z+q)**2)==0

# Realized boundary controls: J(2d,d), with vertices the d-subsets
# and edges joining pairs sharing d-1 elements. Check the actual Q-path
# at theta1, its last Schur product, and both local roots from its array.
for d in (5,8,13):
    k=d*d
    shell=[int(s.binomial(d,i))**2 for i in range(d+1)]
    cos=[]
    for j in range(d+1):
        th=(d-j)**2-j
        row=[F(1),F(th,k)]
        for i in range(1,d):
            ci,bi=i*i,(d-i)**2
            row.append(((th-k+ci+bi)*row[-1]-ci*row[-2])/bi)
        assert th*row[-1]==k*row[-2]
        cos.append(row)
    for j in range(d+1):
        support={h for h in range(d+1)
                 if sum(n*v*w*y for n,v,w,y in zip(shell,cos[1],cos[j],cos[h]))}
        assert support=={h for h in (j-1,j+1) if 0<=h<=d}
    assert [a*b for a,b in zip(cos[1],cos[d])]==cos[d-1]
    roots=[-(1-row[2])/(row[1]-row[2]) for row in (cos[1],cos[d])]
    gaps=[a-b for a,b in zip(cos[1],cos[1][1:])]
    assert roots==[-2,d-2] and set(gaps)=={F(2,d)}
    print("Johnson",2*d,d,"Q-order=decreasing adjacency order; local roots",
          list(map(str,roots)),"beta=2 (boundary)")
```
