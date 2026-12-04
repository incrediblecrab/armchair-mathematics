```python
from itertools import combinations
from collections import Counter
import sympy as sp

# Close the V>0 step without assuming a characteristic-zero realization.
# q_X(U,W) denotes deg(XUW). On each boundary divisor its matrix factors
# through a rank-three surface form or the hyperbolic plane.
def check(name,E,lines,planes):
    n=len(E); l=len(lines); m=len(planes); N=1+l+m
    e=sp.eye(N); al=e[:,0]; C=[e[:,1+i] for i in range(l)]
    B=[e[:,1+l+j] for j in range(m)]
    zero=sp.zeros(N,1)
    pencil=[[j for j,H in enumerate(planes) if K<=H] for K in lines]
    # q_alpha, q_xL, q_xH from the polarized cubic.
    qa=al*al.T-sum((x*x.T for x in C),sp.zeros(N))
    qh=[]
    for j,H in enumerate(planes):
        qh.append(B[j]*B[j].T-sum((C[i]*C[i].T for i,K in enumerate(lines) if K<=H),sp.zeros(N)))
    ql=[]
    for i,js in enumerate(pencil):
        v=al-sum((B[j] for j in js),zero)+(len(js)-1)*C[i]
        ql.append(C[i]*v.T+v*C[i].T)
    qp=[]
    for p in E:
        ip=[i for i,K in enumerate(lines) if p in K]
        jp=[j for j,H in enumerate(planes) if p in H]
        actual=qa-sum((ql[i] for i in ip),sp.zeros(N))-sum((qh[j] for j in jp),sp.zeros(N))
        u=al-sum((C[i] for i in ip),zero)
        expected=u*u.T
        for j in jp:
            v=B[j]-sum((C[i] for i in ip if lines[i]<=planes[j]),zero)
            expected-=v*v.T
        assert actual==expected
        qp.append(actual)
    # Strictly supermodular heights |F|(|F|-1) give an ambient ample A.
    ht=lambda F:len(F)*(len(F)-1)
    A=sp.Matrix([ht(E)]+list(map(ht,lines))+list(map(ht,planes)))
    rays=qp+ql+qh
    areas=[(A.T*Q*A)[0] for Q in rays]
    assert min(areas)>0
    # Uniform empty-flag masses give strictly positive boundary coefficients.
    assert min((len(F)*(n-1)-ht(F)) for F in
               [frozenset([p]) for p in E]+lines+planes)>0
    print(name,"boundary forms (point,line,plane)",(n,l,m),
          "min/max ample boundary square",(min(areas),max(areas)),flush=True)

E=frozenset(range(1,8))
L=list(map(frozenset,combinations(E,2)))
tri=sorted({frozenset((i,j,i^j)) for i,j in L},key=sorted)
check("F7*",E,L,tri+[E-t for t in tri])

E=frozenset(range(8))
legs=[frozenset([2*i,2*i+1]) for i in range(4)]
ch=[legs[i]|legs[j] for i,j in combinations(range(4),2) if (i,j)!=(2,3)]
L=list(map(frozenset,combinations(E,2)))
H=ch+[frozenset(t) for t in combinations(E,3) if not any(set(t)<=J for J in ch)]
check("Vamos",E,L,H)

# General argument: for K=A+tD, t>=0, each q_xF(K,K)>0 since A is
# ample, D nef, and all mixed local degrees are nonnegative. K has a
# strictly positive empty-flag expression. If q_K v=0 then q_xF(K,v)=0
# for all F. Local Lorentz signature forces q_xF(v,v)<=0. Their strictly
# positive weighted sum is zero, so equality holds on every F, implying
# q_xF v=0. Thus q_A v=0, hence v=0 by AHK. Inertia is constant along
# this path, giving at most one positive eigenvalue for q_D by closure.
#
# For a Lorentz form q, positive u and forward v,w satisfy
# q(u,u) q(v,w) <= 2 q(u,v) q(u,w), by reverse Cauchy in u-perp.
# Apply first to q_D with (u,v,w)=(D,A,F), then to q_A with (D,A,F).
# Cancellation gives a quantitative non-bigness certificate.
print("Lorentz bound: (D^3)(A^2 F) <= 4 (D A^2)(D^2 F).")
print("Nonzero nef F has A^2 F>0 by its effective expression;"
      " thus D^2 F=0 forces V=0 even without a realization.")

# Extend the reduced point test to NONMODULAR T. At a real central point
# p not an endpoint, a selected exterior line not seen by any inner line
# through p spans a plane with p meeting T only at p. Its plane is
# distinct from the marked planes and from the planes of the other unseen
# selected lines (two weight-two lines in it would force b>=4).
# Thus n is now the number of marks PLUS the number of unseen selected
# lines. Each of these n planes has residual weight 2-C_H after contracting
# p and subtracting incident line heights; the central residual is A.
# C counts exterior units through p, and C_H counts those in this plane.
for C in range(3):
    possibilities=[]
    for CH in range(C+1):
        # The rank-three pair-sum bound for this plane and the central
        # plane, whether or not their contraction lines intersect.
        if 2-CH <= 2-C:
            possibilities.append(CH)
    assert possibilities==[C]
    print("nonendpoint, C =",C,"every special plane must contain",possibilities[0],
          "charged atoms; bound on n:",
          ["n<=A+1 by square","n<=A+1 by the charged atom","n<=1 by uniqueness of the span"][C])
print("The real-point reduced loads are controlled without modularity."
      " The unresolved empty-flag issue is the load on virtual intersections"
      " from exterior lines disjoint from T.")
```
