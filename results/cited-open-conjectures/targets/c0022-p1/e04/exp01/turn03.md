```python
import sympy as S
from collections import Counter

# Strengthen the antipodal catalogue filter at d=7. Write p=u1, t=u2,
# delta=1/k, s=c2/k, L=(a1+1)/k. A reversal requires
# p>11/25 and 0<t<1/49. Since u3>0, recurrence (7) at i=2 gives
# delta <= s < t. Recurrence at i=1 gives the identity below.
p,t,delta,s,L = S.symbols("p t delta s L")
Q = S.Rational
identity = S.expand((L-delta)*p + (1-L)*t + delta - p**2)
assert S.expand(identity - (L*(p-t) - (p**2-t-delta*(1-p)))) == 0
# Thus (L-s)(p-t) > p^2-2t+t^2. Check that the latter exceeds
# (p-t)/3 throughout the reversal region by a positive-coefficient shift.
P,T = S.symbols("P T")
f = 3*(p**2-2*t+t*t)-(p-t)
lower = S.expand((3*p*p-p-5*t).subs({p:Q(11,25)+P,t:Q(1,49)-T}))
assert S.expand(f-(3*p*p-p-5*t)) == 3*t*t
assert all(v>0 for v in S.Poly(lower,P,T).coeffs())
print("d=7, double cover, necessary reversal region: p>11/25, t<1/49")
print("exact lower bound for 3*(p^2-2t+t^2)-(p-t):", lower)
print("consequence: (a1+1-c2)/k > 1/3; k>49")

# In the local graph, closed neighbourhoods of two nonadjacent vertices
# have intersection <=c2-1. Inclusion-exclusion now rules out an independent
# triple. A nonadjacent pair exists (b1>0), so 2*(a1+1)<=k+c2-1.
# Its local complement H is triangle-free, b1-regular, b1/k>24/49.
# A shortest odd cycle of length h in H would have h>=5 and each vertex
# has at most two neighbours on it, so h*b1<=2k, impossible.
deglo = (1-Q(1,49))/2
assert deglo > Q(2,5)
crossmax = Q(1,2)-deglo
assert 2*crossmax < Q(1,2)
print("local complement: b1/k >", deglo,
      "; bipartite, equal parts; local graph cross-degree/k <", crossmax)
# Each local side is a k/2-clique. Any mixed clique has size <=2*cross-degree.
# Thus each vertex lies on exactly two cliques of size k/2+1, and each edge
# on exactly one. For their vertex-clique incidence N, A+2I=N*N.T.
# The resulting -2 eigenspace is too large for an antipodal double cover:
# A_d=v_d(A) is a fixed-point-free involution, with both ranks |X|/2.
kmin=50
rankbound=Q(2,1)/(kmin//2+1)
assert 1-rankbound>Q(1,2)
print("rank(N)/|X| <=",rankbound,
      "; -2 multiplicity/|X| >=",1-rankbound,"> 1/2: contradiction")

# Additional realized catalogue rows: bipartite doubles of the four
# non-cubic, non-cubical sporadic triangle-free SRGs below. Diameter five
# is their odd girth. Give an existence reference rather than assuming
# realizability of a feasible SRG parameter set.
rows=[
    ("Hoffman-Singleton",50,7,1,"Hoffman-Singleton graph (Moore graph of degree 7)"),
    ("Gewirtz",56,10,2,"disjoint hexads of S(3,6,22) avoiding a fixed point"),
    ("M22",77,16,4,"disjoint hexads of S(3,6,22)"),
    ("Higman-Sims",100,22,6,"Higman-Sims construction from S(3,6,22)"),
]
x=S.symbols("x")
for name,v,k,mu,ref in rows:
    assert v == 1+k+k*(k-1)//mu
    b=[k,k-1,k-mu,mu,1,0]
    c=[0,1,mu,k-mu,k-1,k]
    A=S.Matrix(6,6,lambda i,j: b[i] if j==i+1 else c[i] if i==j+1 else 0)
    char=A.charpoly(x).as_poly()
    roots=char.all_roots()
    assert len(set(roots))==6 and roots[-1]==k
    th=roots[-2]
    u=[S.Integer(1),th/k]
    for i in range(1,5):
        u.append(S.factor((th*u[i]-c[i]*u[i-1])/b[i]))
    assert th*u[5]==c[5]*u[4] and u[5]==-1
    R={i:S.factor(i*i*(1-u[1])/(1-u[i])) for i in (3,4,5)}
    print(name,"double: n =",2*v,"|",ref,"| theta1 =",th,
          "| eligible scores =",R,"| signs vs endpoints =",
          tuple(S.sign(R[3]-R[i]) for i in (4,5)))
```
