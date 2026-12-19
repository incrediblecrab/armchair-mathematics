```python
from itertools import product, combinations
from functools import reduce
from math import gcd
from fractions import Fraction as F
import sympy as sp

# Close the unresolved end of the SAME t=1/2 pencil bound from run 4.
# Write h_j=D u_j, D=diag(a,sqrt(c),sqrt(c)), a^2=1-c.
# By independent sign flips take u_j=(z_j,v_j), 0<=z_j<=1.
# delta_j=1-z_j, U=sum(delta), Q=sum(delta^2), V=sum(|v_j|^2)<=2U-Q.
# Eight representatives: 5 majority rows N, 3 tie rows T.
N = sp.Matrix([[1]*4]+[[1-2*(i==j) for j in range(4)] for i in range(4)])
T = sp.Matrix([s for s in product((-1,1),repeat=4) if s[0]==1 and sum(s)==0])
E,J = sp.eye(4),sp.ones(4)
assert N.T*sp.ones(5,1)==3*sp.ones(4,1)
assert T.T*T==4*E-J
assert N.T*N+T.T*T==8*E

# U>=3/2: sum z<=5/2, hence sum z^2<=9/4 by maximizing the convex
# quadratic on the sliced cube. Enumerate its vertices exactly.
vertices = set()
for free in range(4):
    for bits in product((0,1),repeat=3):
        for x in (0,1,F(5,2)-sum(bits)):
            z=list(bits)
            z.insert(free,x)
            if 0<=x<=1 and sum(z)<=F(5,2):
                vertices.add(tuple(z))
assert max(sum(x*x for x in z) for z in vertices)==F(9,4)
# Thus (E norm)^2 <= E norm^2 <= (1-2c)*9/4+4c = 9/4-c/2.

# 0<U<=3/2. Write Z_s=sum s_j*z_j, P_s=|sum s_j*v_j|^2.
# For N, Z_s>=2-U>0: majorize the square root by its tangent at a*Z_s.
# For T, majorize by its tangent at a*U (i.e. sqrt(x)<=(b+x/b)/2).
# The Gram identities above give
#   8 E norm <= 12a-a*ell + c*B/(2a),
#   ell=2(U^2-Q)/U,  B=sum_N P_s/Z_s + sum_T P_s/U.
U,Q,L,a,c=sp.symbols('U Q L a c', positive=True)
ell=2*(U**2-Q)/U
assert sp.simplify(12-3*U+3*U/2+(4*Q-U**2)/(2*U)-(12-ell))==0
V=(2*U-Q).subs(Q,U**2-U*L/2)
# For U<=1 use sum_T P_s<=4V, sum_all P_s<=8V and 1/U>=1/(2-U).
assert sp.simplify((4/U+4/(2-U))*V-(8+4*L/(2-U)))==0
# For 1<=U<=3/2 every weight <=1/(2-U); Q<=U implies ell>=2(U-1).
assert sp.simplify(8*V/(2-U)-(8*U+4*U*L/(2-U)))==0
assert sp.simplify(ell-2*(U-1)-2*(U-Q)/U)==0
assert sp.simplify(16-(4+4*U/(2-U))-8*(3-2*U)/(2-U))==0
# Hence B<=8+16*ell in both regimes. For c<=1/9, 8c<=a^2.
# The resulting constant 12a+4c/a is <=12 since a>=1/2.
assert sp.factor((12*a-12*a*a-4*c).subs(c,1-a*a))==4*(1-a)*(2*a-1) or \
       sp.expand((12*a-12*a*a-4*c).subs(c,1-a*a)-4*(1-a)*(2*a-1))==0
# U=0 is the axial score 3a/2. This closes [0,1/9] without a mesh.
print("small-c certificate: U=0: 3a/2; 0<U<=3/2: <=3a/2+c/(2a);",
      "U>=3/2: <=sqrt(9/4-c/2). All <=3/2 on [0,1/9].")

# Combine with run 4's exact rational outer-cover results.
edges=[8,10,12,16,20,24,28,32,36,40,44,48,56,64]
bounds=list(map(F,["784645/524288","50049363/33554432","6272427/4194304",
                   "49900245/33554432","24802111/16777216","24645897/16777216",
                   "24481625/16777216","48621013/33554432","48306463/33554432",
                   "23993209/16777216","47857943/33554432","12148585/8388608",
                   "49159521/33554432"]))
assert len(bounds)+1==len(edges) and F(edges[0],128)<=F(1,9)
assert F(edges[-1],128)==F(1,2) and max(bounds)<F(3,2)
print("large-c certificate: largest slab bound =",max(bounds),
      "; unrestricted four-setting pencil separated for every c")

# Extend the four-setting certificate to arbitrary block multiplicities.
# For fixed h_1,...,h_4, f(q)=E_s |sum s_j q_j h_j| is convex homogeneous.
# g(q)=E_s |sum s_j q_j| is LINEAR on each sign chamber in the orthant.
# It suffices to check f<=g on its rays. Each ray has 3 independent
# active hyperplanes from the coordinate planes and signed-sum planes.
S=sp.Matrix([(1,)+s for s in product((-1,1),repeat=3)])
normals=list(E.tolist())+list(S.tolist())
rays=set()
for rows in combinations(normals,3):
    M=sp.Matrix(rows)
    v=[(-1)**j*int(M[:,[k for k in range(4) if k!=j]].det()) for j in range(4)]
    if not any(v) or min(v)<0<max(v):
        continue
    div=reduce(gcd,map(abs,v))
    rays.add(tuple(abs(x)//div for x in v))
profiles={r:sum(tuple(sorted(q,reverse=True))==r for q in rays)
          for r in {tuple(sorted(q,reverse=True)) for q in rays}}
assert profiles=={(1,0,0,0):4,(1,1,0,0):6,(1,1,1,1):1}
for r,count in sorted(profiles.items()):
    print("ray",r,"multiplicity",count,"exact scalar cap",
          F(sum(abs(int(x)) for x in S*sp.Matrix(r)),8))
# Singleton cap: |h|<=1. Pair cap: take unit preimages u,v by convexity;
# u+v and u-v are orthogonal, so Cauchy and a^2+c=1 give
# (|D(u+v)|+|D(u-v)|)/2<=1. Fourfold cap was just verified.
# Condition on the absolute sign sums within each block to apply f<=g.
# Averaging g gives E|sum of n independent signs|=beta_n.
print("All (m,1,1,1) excluded, even with arbitrary preparations;",
      "same for any four block sizes with fixed decoder-axis pairs per block.")

# Unrestricted n=5 also follows by averaging the five four-setting deletions.
# Each sign-vector sum is 1/4 of the sum of its five deletions.
assert F(5,4)*F(3,2)==F(15,8)
assert F(1,2)+F(15,8)/10==F(11,16)
print("Unrestricted n=4 and n=5: (S1+S2)/2 <= 11/16, attainable by majority.")
```
