```python
from collections import Counter
import networkx as nx
import sympy as sp

# A uniform certificate: minimize R(b) on the real box 1 <= b_i <= B_i.
# Differentiate a generic edge in direction b_x, allowing both degrees to vary.
h = sp.symbols("h", real=True)
U,V,D,E = sp.symbols("U V D E", positive=True)
i,j,k,l = sp.symbols("i j k l", real=True)
edge = (U+i*h)*(V+j*h)/sp.sqrt((D+k*h)*(E+l*h))
deriv = (i*V+j*U-U*V*(k/D+l/E)/2)/sp.sqrt(D*E)
assert sp.simplify(sp.diff(edge,h).subs(h,0)-deriv) == 0

# Grouping contributions by y~x, the derivative is a sum of positive factors
# times sum_{z~y} b_z*(2-sqrt(D_x/D_z)). Choose x minimizing D_x/b_x
# among nonunit bags. A largest bag gives D_x <= 3*b_x. Thus for every z,
# b_z*D_x/D_z <= 3*b_x (use the minimizing ratio if b_z>1, D_z>=1 otherwise).
B,C = sp.symbols("B C", positive=True)
slack = 2*C + 3*B/8 - sp.sqrt(3*B*C)
assert sp.simplify(slack-(sp.sqrt(2*C)-sp.sqrt(3*B/8))**2) == 0
local_lower = sp.simplify(B-2*(3*B/8))
assert local_lower.is_positive
print("Subcubic quotient: each derivative bracket >=",local_lower,
      "; no box minimizer has a nonunit bag.")

# Sharp unit-quotient degree-defect budget per distinct root. Count at most
# two (3,2) cycle edges per root, and inspect its whole tail exactly.
v = 1/sp.sqrt(2)
w = 1/sp.sqrt(3)
cycle_edge = (v-w)**2
short_tail = (1-w)**2
long_tail = (1-v)**2 + (v-w)**2
assert sp.simplify(short_tail-long_tail-2*(1-v)*(v-w)) == 0
A = sp.expand(2*cycle_edge + short_tail)
assert (1-A).is_positive
print("n-2R at unit bags <=", A, "times number of tails; margin per tail >=",
      sp.expand((1-A)/2))

# Independent certificates from actual expanded edge sets and all distances,
# including the exceptional radius-one quotient and the shared-root case.
def audit(k, arms, overrides):
    q = nx.cycle_graph(k)
    for x, lengths in arms.items():
        for t in lengths:
            nx.add_path(q,[x]+list(range(len(q),len(q)+t)))
    b = [overrides.get(x,1) for x in q]
    g = nx.Graph()
    for x,y in q.edges:
        g.add_edges_from(((x,i),(y,j)) for i in range(b[x]) for j in range(b[y]))
    hist = Counter(g.degree(x)*g.degree(y) for x,y in g.edges)
    D = [sum(b[y] for y in q[x]) for x in q]
    folded = Counter()
    for x,y in q.edges:
        folded[D[x]*D[y]] += b[x]*b[y]
    assert hist == folded
    e = nx.eccentricity(g)
    r = min(e.values())
    margin = sp.simplify(sum(c/sp.sqrt(d) for d,c in hist.items())-r+1)
    assert margin.is_positive
    print("cycle/arms/bags",k,arms,overrides,"rad Q/G",nx.radius(q),r,
          "diam G",max(e.values()),"hist",sorted(hist.items()),"margin",margin)

audit(6,{0:(3,),2:(3,),4:(3,)},{})
audit(6,{0:(3,),2:(3,),4:(3,)},{0:2,1:3,7:5})
audit(3,{0:(1,)},{0:2})
audit(4,{0:(5,6)},{0:2,3:4,6:3})
```
