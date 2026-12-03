```python
import sympy as S
import networkx as nx

Q, rt = S.Rational, S.sqrt
a, b, c, q, z = S.symbols("a b c q z", positive=True)
D, F = 1+b+c, b+2*c
print("AM-GM remainder:", S.factor(1-q*a*b-((1-q*a*a)+(1-q*b*b))/2))
print("unmerged, merged endpoint coefficients:",
      S.factor(1-D/F), S.factor(1-D/(2*F)))
print("local identity residual:", S.factor(c*(1-D/F)+b*(1-D/(2*F))-(D-2)/2))
print("isolated endpoint: actual saving 0; formal incidence target", Q(1-2, 2))

# This fold has a merged edge with an endpoint whose degree drops,
# a second nontrivial component, and an isolated vertex.
A = nx.Graph([(0,1),(0,2),(0,3),(0,4),(0,7),(1,2),(1,5),(5,6),(3,4)])
L = nx.single_source_shortest_path_length(A, 0)
h = max(L.values())
def double(shared, omit):
    H = nx.Graph()
    for side in (0,1):
        lab = {v: (v, -1 if v in shared else side) for v in A if v not in omit}
        H.add_nodes_from(lab.values())
        H.add_edges_from((lab[u],lab[v]) for u,v in A.edges if u in lab and v in lab)
    return H
def weight(G, edges):
    return S.simplify(sum(1/rt(G.degree(u)*G.degree(v)) for u,v in edges))
H = double(set(A[0]), {0})
W = weight(A, [(u,v) for u,v in A.edges if 0 not in (u,v)])
Rfold = weight(H, H.edges)
print("mixed fold: component orders, tip distance, W-Rfold/2:",
      sorted(map(len,nx.connected_components(H))),
      nx.shortest_path_length(H,(6,0),(6,1)), S.expand(W-Rfold/2))
for i in range(h+1):
    B = {v for v in A if L[v]<=i}
    H = double(B, set())
    tip0, tip1 = ((6,-1),(6,-1)) if i==h else ((6,0),(6,1))
    I = weight(A, A.subgraph(B).edges)
    slack = S.simplify(2*weight(A,A.edges)-I-weight(H,H.edges))
    assert S.sign(slack) in (0,1)
    print("closed ball i, tip distance, 2R(A)-I_i-R(double):",
          i, nx.shortest_path_length(H,tip0,tip1), slack)

# Exact cutoffs: replace 4M/sqrt(k+ell) by C=33/4 or 17/2.
# k^2/s+(C-2)s >= 2k sqrt(C-2) >= 5k.
print("small-M squared margins and root-budget margins:",
      (Q(33,4)**2-68, 47**2-2*33**2),
      (Q(17,2)**2-72, 5-Q(17,2)*Q(7,12)))

# Edge charge: endpoint square roots a<=b=a+p, local maximum M=b+z.
p = S.symbols("p", nonnegative=True)
M = b+z
num = (M+a)*(M+b)-b*(M+b)-a*(M+a)
print("edge-charge numerator:", S.expand(num.subs(b,a+p)))
print("off-path and geodesic-neighbor squared margins:",
      Q(9,20)**2-Q(1,5), Q(29,20)**2-2)

# Normalizing the internal-weight upper bound by sqrt((k+2)/4):
# k=2 uses 1/sqrt(2)<3/4; k>=3 uses 3/sqrt(5/4)<11/4
# and (k+sqrt(2)-1)^2 < k(k+2).
k = S.symbols("k", positive=True)
print("normalization margins:", Q(3,4)**2-Q(1,2),
      Q(11,4)**2-9/Q(5,4), S.expand(k*(k+2)-(k+rt(2)-1)**2))

def step(j,d):
    return ((d/(j+Q(11,4))-1)/(Q(9,20)+Q(11,10)/d))**2
for j,d,target in [(2,18,29),(4,29,45),(6,45,76),(8,76,169)]:
    slack = step(j,d)-target
    assert slack > 0
    print("growth j,d -> target; exact excess:", j,d,target,slack)
j = 10+z
d = (j+3)**2
tail = S.factor(d/(j+Q(11,4))-1-(j+5)*(Q(9,20)+Q(11,10)/d))
num, den = S.fraction(tail)
print("tail margin for j=10+z:", S.expand(num), "/", S.factor(den))
assert all(x>0 for x in S.Poly(num,z).all_coeffs())
```
