```python
from itertools import combinations
from functools import cache
from fractions import Fraction
import numpy as np
import sympy as sp

q,N,D1,D2,D3 = sp.symbols("q N D1 D2 D3")
Q = q**2+q+1
D = (q+1)*(q**2+1)
P = q**4+D
s = q**2*(q**2+1)*Q

# Keep a full PG(3,q) hyperplane and any nonempty affine set X.
# Dk counts the affine k-flats meeting X. Above each affine flat the
# interval is projective. Contracting an infinity flat projects X.
A = N*q**6
U = A+q**3*D1
V = N*q**3*D+q**2*D2
T = N*s+q**3*D3
J = N*s+q*Q*(D1+D3)
rel = sp.factor(q**2*Q*U*T-P*A*J)
assert sp.expand(rel-q**7*Q*(q*D1-N*D)*(q*N+D3)) == 0
print("Full hyperplane: gap relative to full PG, factored:",rel)

# All 65,535 nonempty affine sets for q=2, counted by actual cosets.
am = (1<<16)-1
lin = {am}
for d in range(1,16):
    h = sum(1<<p for p in range(16) if (p&d).bit_count()%2==0)
    lin.update([l&h for l in lin])
masks = np.arange(1,65536,dtype=np.int64)
ns = np.array([int(m).bit_count() for m in masks])
ds = []
for k in (1,2,3):
    flats = {sum(1<<(p^v) for p in range(16) if l>>p&1)
             for l in lin if l.bit_count()==1<<k for v in range(16)}
    ds.append(sum(((masks&l)!=0).astype(np.int64) for l in flats))
f = sp.lambdify((q,N,D1,D2,D3),(A,U,V,T,J),"numpy")
aa,uu,vv,tt,jj = f(2,ns,*ds)
assert np.all(28*uu*tt-31*aa*jj == 2**7*7*(2*ds[0]-15*ns)*(2*ns+ds[2]))
rat = [Fraction(int(u*t),int(a*j)) for a,u,t,j in zip(aa,uu,tt,jj)]
print("q=2 full-hyperplane sets, minimum, multiplicity, next ratio:",
      len(rat),min(rat),rat.count(min(rat)),min(v for v in rat if v>min(rat)))

# Keep all points OUTSIDE a plane, but now allow every possible subset
# inside it, not just a triangle. Compute the flag counts including the
# case when the distinguished ambient plane fails to be a matroid flat
# of rank three.
a,e,t,b = sp.symbols("a e t b")  # deleted points, empty/singleton lines, plane spans
@cache
def g(m,k):
    if not 0<=k<=m: return 0
    if k==0 or k==m: return 1
    return sp.expand(g(m-1,k-1)+q**k*g(m-1,k))
def inside(S):
    pts,ls,inc = Q-a,Q-e-t,(Q-a)*(q+1)-t
    value = inc if 1 in S and 2 in S else pts if 1 in S else ls if 2 in S else 1
    return value*(b if 3 in S else 1)
def alpha(S):
    ans = 0
    for j in range(len(S)+1):
        v = S[j-1] if j else 0
        if v>3: break
        c = inside(S[:j])
        if j<len(S):
            k = S[j]
            c *= g(5-v,k-v)-g(3-v,k-v)
            for x,y in zip(S[j:],S[j+1:]):
                c *= g(5-x,y-x)
        ans += c
    return ans
sub = {R:alpha(R) for k in range(5) for R in combinations(range(1,5),k)}
def W(S):
    return sp.expand(sum((-1)**len(R)*v for R,v in sub.items() if set(S)<=set(R)))
A,U,V,T,J = [W(S) for S in ((),(1,),(2,),(3,),(1,3))]
def relative(par):
    aa,uu,tt,jj = [f.subs(par,simultaneous=True) for f in (A,U,T,J)]
    return sp.expand(q**2*Q*uu*tt-P*aa*jj)
K = q**4+2*q**3+2*q**2+q+1
expected = q**5*Q*(P-a)*(q**3*D*a-K*e-q**4*t)+q**4*(q+1)*Q*e*t
assert sp.expand(relative({b:1})-expected)==0
# At least q deleted incidences on every empty or singleton line, and at
# most q+1 such incidences per deleted point (all damage is in one plane).
x,y = sp.symbols("x y")
print("Spanning plane: positive coefficients certifying q^4*(q^2+1)>K:",
      sp.Poly((q**4*(q**2+1)-K).subs(q,2+x),x).all_coeffs()[::-1])
for k,params,shift in (
        ("empty",{a:Q,e:Q,t:0,b:0},{q:x+2}),
        ("one point",{a:Q-1,e:q**2,t:q+1,b:0},{q:x+2}),
        ("collinear k>=2",{a:Q-2-x,e:q*(q-1-x),t:q*(2+x),b:0},{q:1+x+y})):
    # In the last line k=2+x and q+1-k=y.
    r = sp.Poly(relative(params).subs(shift),x,y)
    assert min(r.coeffs())>=0
    print("Nonspanning plane, nonzero coefficients, constant, smallest nonzero:",
          k,len(r.terms()),r.coeff_monomial(1),min(r.coeffs()))
```
