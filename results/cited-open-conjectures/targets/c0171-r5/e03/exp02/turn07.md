```python
from fractions import Fraction as F
from math import isqrt
import sympy as sp

# Same model: a simple chord graph B, connected on its h terminals,
# on a cycle with arbitrary positive lengths between terminals.
# b=|E(B)|-h+1 counts cycles of the CHORD GRAPH, not the whole core.
# D=max degree of the core, k=n-2*rad, a=#degree-1 vertices of B,
# t=#subdivided rim segments. Seek a uniform exact core-gap screen.

u = 1/sp.sqrt(3) - sp.Rational(1,2)
g = sp.Rational(3,2) - sp.sqrt(2)
A = sp.Rational(3,2) - 2/sp.sqrt(3)
c = A + g/2
J = sp.sqrt(2) + 2/sp.sqrt(3) - sp.Rational(3,2)
assert sp.simplify(sp.Rational(1,4) + 3*u**2 + u - A) == 0
assert 1 < J and J < sp.Rational(11,10)
assert A > g/2 > 0

# Temporarily replace subdivided rim segments by direct edges, keeping
# any parallel chord. Degrees of terminals stay the same. Relative to
# 1/2, degree-3 terminals are on the opposite side from degrees d>=5.
# In F_H=sum_edges (1/sqrt(i)-1/sqrt(j))^2 the squared terms at each
# degree-3 terminal sum to 3u^2. Its ONE chord costs <=u extra for
# the opposite-sign cross term, since 2*(1/2-1/sqrt(d))<=1.
# Charge the RIM cross terms to the high ends: <=4u*(1/2-1/sqrt(d))
# per high terminal, since each has just two rim neighbors.
#
# Restoring a subdivided ij adds 2*z_i*z_j <= z_i^2+z_j^2,
# z_i=1/sqrt(2)-1/sqrt(i). Baseline price g=2*z_4^2 per subdivided
# segment. High ends pay at most 2*(z_d^2-z_4^2) more per terminal.
x = sp.symbols("x", positive=True)  # x=sqrt(d)
y = sp.Rational(1,2) - 1/x
z = 1/sp.sqrt(2) - 1/x
z4 = 1/sp.sqrt(2) - sp.Rational(1,2)
assert sp.simplify(2*z4**2-g) == 0
slack = (x-2)*(1-J/x+1/x**2)
assert sp.simplify((x*x-4)/4 - x*x*y*y - 4*u*y
                   - 2*(z*z-z4*z4) - slack) == 0
# For x>=2 both factors of slack are nonnegative and increasing:
# derivative of the second factor has sign J*x-2.
assert 1-J/2 > 0 and 2*J-2 > 0

# Summing (d-4) over d>=5 gives a+2b-2 by the chord handshake.
# Keep the slack at one maximum-degree terminal, dropping the rest.
# F_H <= A*a + g*t + (b-1)/2 - slack(sqrt(D)).
#
# Any spanning tree with ell leaves gives k+2>=ell. Extending a
# D-star gives k+2>=D. A chord spanning tree has ell>=a leaves.
# Hang each subdivided arc's interior as a pendant path at one end.
# If both ends are chord-tree leaves, choose attachment ends in a
# vertex cover of the corresponding rim edges on those leaves. They
# form disjoint paths on a proper subset of the rim, so <=ell/2
# attachment ends suffice. Thus k+2>=t+ell/2 and also k+2>=a.
# Since A>g/2, this proves F_H<=c*(k+2)+(b-1)/2-slack(sqrt(D)).
#
# If b<=p*(k+2), then 2*(R(H)-rad(H)-1)=k-2-F_H is at least
# (1-c-p/2)*(k+2)-7/2+slack(sqrt(D)). If this is nonnegative,
# NO first leaf layer can violate, regardless of cover or interactions.

# Certify numerical thresholds using only rational square-root bounds.
Q = 10**16
def sqrt_bounds(v):
    j = isqrt(v*Q*Q)
    return F(j,Q), F(j+(j*j != v*Q*Q),Q)

r2,R2 = sqrt_bounds(2)
r3,R3 = sqrt_bounds(3)
c_lo = F(9,4)-2/r3-R2/2
c_hi = F(9,4)-2/R3-r2/2
j_lo = r2+2/R3-F(3,2)
j_hi = R2+2/r3-F(3,2)

def bracket(D,p):
    d,h = sqrt_bounds(D)
    f = (d-2)*(1-j_hi/d+F(1,D))
    g1 = (h-2)*(1-j_lo/h+F(1,D))
    return ((1-c_hi-p/2)*D-F(7,2)+f,
            (1-c_lo-p/2)*D-F(7,2)+g1)

for p in (F(1),F(11,10),F(6,5)):
    assert 1-c_hi-p/2 > 0
    D = next(D for D in range(4,200) if bracket(D,p)[0] > 0)
    assert bracket(D-1,p)[1] < 0
    lo,hi = bracket(D,p)
    print("b/(k+2) <=", p, "ALL maximum degrees >=", D,
          "bare gap minus 1 at least", (lo*10**6//2)/10**6,
          "(downward rounded)")
    print("exact lower bound at threshold:",
          sp.expand(((1-c-sp.Rational(p.numerator,2*p.denominator))*D
                     -sp.Rational(7,2)+slack.subs(x,sp.sqrt(D)))/2))

# Independent edge-sum check of the closest finite optimized result.
from collections import Counter, deque
n=6
E=[(i,(i+1)%n) for i in range(n)]+[(0,2),(0,3),(1,3),(1,4)]
def cert(n,E):
    adj=[[] for _ in range(n)]
    for v,w in E:
        assert v!=w and w not in adj[v]
        adj[v].append(w); adj[w].append(v)
    ecc=[]
    for v in range(n):
        d={v:0}
        q=deque([v])
        while q:
            w=q.popleft()
            for u1 in adj[w]:
                if u1 not in d:
                    d[u1]=d[w]+1
                    q.append(u1)
        assert len(d)==n
        ecc.append(max(d.values()))
    P=Counter(len(adj[v])*len(adj[w]) for v,w in E)
    return ecc,dict(sorted(P.items())),sum(k/sp.sqrt(p) for p,k in P.items())-min(ecc)
old=cert(n,E)
new=cert(9,E+[(2,6),(4,7),(5,8)])
assert sp.simplify(new[2]-2/sp.sqrt(3))==0
print("explicit optimum witness: old",old,"augmented",new,
      "exact leaf cost",sp.expand(1+new[2]-old[2]))
```
