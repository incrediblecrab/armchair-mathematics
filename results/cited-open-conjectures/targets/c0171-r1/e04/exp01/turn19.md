```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import networkx as nx

# Close the population relaxation using information it did not impose:
# the SAME arm vertices must pay their Randic cost and supply the
# extra order needed by a spanning tree extending a maximum-degree star.
#
# B = residual nontrivial 2-connected block, d = Delta(B), b = |B|.
# There are p arms, and s in {0,1} have length two; n=b+p+s.
# This calculation concerns minimum-order, then minimum-size,
# counterexamples, not arbitrary graphs passing the singleton test.

F = 10**9
def sqrtlo(q):
    q = Q(q)
    return Q(isqrt(F*F*q.numerator//q.denominator), F)

# First dispose of d<=5. If v is an unarmed core vertex, each neighbor
# u has at most one exterior neighbor. All its other surviving neighbors
# have degree >=2. If u has a leaf, then d_u>=3. Thus the mean inverse
# square root degree of N(u)\{v} is <= (1+1/sqrt(2))/2.
# The AM-GM deletion charge at u is at most that mean/(2 sqrt(d_u)).
# Even at d_v=5 the removed edge pays strictly more.
inv2 = sqrtlo(Q(1,2))
assert sqrtlo(Q(1,5)) > (1+inv2+Q(1,F))/4
print("d<=5: every unarmed vertex passes singleton deletion; every tip does too.")

# There is one non-cut target for each base vertex (itself if unarmed,
# its tip otherwise). With b distinct center witnesses all b base
# vertices must be centers. In d_B(x,y)+arm_length[y] each row has
# a unique maximum r in a distinct column. Thus each column also has
# a unique maximum r, so the farthest vertices in B form a permutation
# and ecc_B(y)=r-arm_length[y]. Adjacent vertices cannot have different
# base eccentricities: if they did, the higher one's farthest vertex
# would maximize both columns. Hence all arms have equal length.
# The paired base has even order b>=4. Peeling one layer costs at least
# b/(2 sqrt(b))>=1 and drops radius by at most one. This contradicts
# minimality. A bridge base instead gives a path.

def coeffs(d):
    # For B, allocate to u the fraction d_v/(d_u+d_v) of edge uv.
    # Per vertex this pays at least c=sqrt(2d)/(d+2).
    c = sqrtlo(2*d)/(d+2)
    # Adding a first leaf to a distinct base parent of original degree a
    # gains >= [1-a*(sqrt(1+1/a)-1)/sqrt(2)]/sqrt(a+1).
    # All its old neighbors still have degree >=2, and a<=d.
    g = (1-(inv2+Q(1,F))/2)*sqrtlo(Q(1,d+1))
    # Extending that leaf to length two; attachment degree >=3.
    eta = inv2-(1-inv2)*(sqrtlo(Q(1,3))+Q(1,F))
    assert 0 < g < c and eta > 0
    return c,g,eta

def lower(r,d,s):
    c,g,eta = coeffs(d)
    # From a degree-d root the depth D in B satisfies D>=r-1-s.
    # Level 1 contains d distinct vertices; every other interior
    # level contains >=2. For the uses below r>=4, hence D>=2.
    b0 = d+2*r-4-2*s
    # Independently a spanning tree extending the d-star has at least
    # d leaves, so n>=2r+d-2, or b+p>=2r+d-2-s.
    # From R(G)>=bc+pg+s*eta, charge b(c-g)+(b+p)g.
    return b0*(c-g)+(2*r+d-2-s)*g+s*eta

# Exact carry-forward of the nonempty degree/radius bins printed in
# turn 18. Including every integer in each bin weakens the test.
prior = [(2,2,5,6),(3,3,5,7),(4,4,5,8),(5,5,5,8),
         (6,7,5,9),(10,11,6,10)]
pairs = {(r,d) for a,b,i,j in prior for d in range(a,b+1)
         for r in range(i,j+1)}
# For r<=4 no profile DP is needed. R<r and R>=sqrt(n-1) give
# n<=r^2. The star bound then gives d<=r^2-2r+2.
for r in range(1,5):
    pairs.update((r,d) for d in range(2,r*r-2*r+3))
tests = []
for r,d in sorted(pairs):
    if d<=5:
        continue
    for s in (0,1):
        gap = lower(r,d,s)-r
        tests.append((gap,r,d,s))
        assert gap>0,(r,d,s,gap)
print("Degree/radius pairs including low radii:",len(pairs),
      "; discharged by full eligibility:",sum(d<=5 for r,d in pairs))
gap,r,d,s=min(tests)
print("Remaining (r,d,s) combinations:",len(tests),
      "; smallest certified rational lower bound on R-r:",gap,
      "at",(r,d,s),"; strictly above 1/20:",gap>Q(1,20))
assert gap>Q(1,20)

# Independently audit all three constituent inequalities against graph
# definitions without assuming negative deletion gains, the trace
# budget, an automorphic pairing, or the result we are trying to prove.
def Rlo(G):
    return sum(sqrtlo(Q(1,G.degree[u]*G.degree[v])) for u,v in G.edges())
def Rhi(G):
    return Rlo(G)+Q(G.number_of_edges(),F)
audit=Counter()
bases=[nx.cycle_graph(14),nx.circular_ladder_graph(12),nx.wheel_graph(11),
       nx.complete_bipartite_graph(3,10),nx.grid_2d_graph(4,9)]
for B0 in bases:
    B=nx.convert_node_labels_to_integers(B0)
    d=max(dict(B.degree()).values())
    c,g,eta=coeffs(d)
    for step in (1,2,5,9):
        for s in (0,1):
            G=B.copy()
            parents=list(range(0,len(B),step))
            for u in parents:
                G.add_edge(u,("tip",u))
            if s:
                G.add_edge(("tip",0),"extra")
            r=nx.radius(G)
            assert Rlo(B)+Q(B.number_of_edges(),F)>=len(B)*c
            assert Rlo(G)-Rhi(B)>=len(parents)*g+s*eta
            assert len(G)>=2*r+d-2
            if r>=4:
                assert len(B)>=d+2*r-4-2*s
                assert Rlo(G)>=lower(r,d,s)
            audit["arm profiles"]+=1
print("Independent graph-definition audits:",dict(audit))
print("No remaining parameter triple under the preceding witness, structural,"
      " trace and integer-DP reductions. This last pass is an exact closure"
      " of those reductions, not an independent enumeration of all graphs.")
```
