```python
from collections import Counter
from itertools import combinations
import sympy as S

# Check every support of a balanced complete tripartite equality point,
# not just the equality point supported on cells 0,5,10.
V = range(15)
A = [[int(4 <= (i-j)%15 <= 11) for j in V] for i in V]
adj = [sum(A[i][j] << j for j in V) for i in V]
def bits(m):
    return [i for i in V if (m >> i) & 1]

support_counts = Counter()
orbit_counts = Counter()
types = Counter()
for m in range(1,1 << 15):
    occupied = bits(m)
    parts = {m & ~adj[i] for i in occupied}
    if len(parts) != 3 or any(g & h for g,h in combinations(parts,2)):
        continue
    parts = sorted(parts)
    groups = [[i for i in V if (m & adj[i]) == (m ^ g)] for g in parts]
    good = set().union(*groups)
    assert set(occupied) <= good
    bad = sorted(set(V)-good)
    assert all(not A[i][j] for G in groups for i,j in combinations(G,2))
    missing = [(i,j) for G,H in combinations(groups,2) for i in G for j in H if not A[i][j]]
    assert all(i not in occupied and j not in occupied for i,j in missing)
    assert all(sum(bool(adj[i] & g) for g in parts) <= 2 for i in bad)
    key = tuple(sorted(g.bit_count() for g in parts))
    support_counts[key] += 1
    orbit = [sum(1 << ((s*i+r)%15) for i in occupied) for s in (-1,1) for r in V]
    if m == min(orbit):
        orbit_counts[key] += 1
        types[len(bad),len(missing)] += 1
print("Equality supports by occupied part sizes:",sorted(support_counts.items()))
print("Dihedral orbit counts:",sorted(orbit_counts.items()))
print("Orbit counts by (#bad cells,#missing good-good bicliques):",sorted(types.items()))

# Local certificate at ANY of those supports, with arbitrary positive
# mass within each of the three base parts, each of total 1.
# Use f = 4N²/9 - P + (r³-T)²/(U-r⁴) for a Rayleigh lower bound r.
N,P,r,T,U = S.symbols("N P r T U")
f = 4*N**2/9-P+(r**3-T)**2/(U-r**4)
base = {N:3,P:6,r:2,T:6,U:18}
variables = (N,P,r,T,U)
grad = [S.diff(f,z).subs(base) for z in variables]
print("Gradient of certified margin at balanced equality, in (N,P,r,T,U):",grad)
def change(*entries):
    return S.expand(sum(a*b for a,b in zip(grad,entries)))

# 1. A bad cell meets at most two occupied parts, in masses a,b <= 1.
# Give it a fixed trial-vector entry (a+b)/2, the Perron extension at
# zero cell weight; all occupied cells have entry 1 at the base.
a,b = S.symbols("a b")
d = a+b
G = S.ones(3)-S.eye(3)
q = S.Matrix([a,b,0])
bad_gain = change(1,2*d,d**2/6,3*(q.T*G*q)[0],4*(q.T*G**2*q)[0])
bad_deficit_gain = 4-2*d  # first variation of 2N²/3-P
residual = bad_gain - bad_deficit_gain/3
assert S.expand(residual-(2-d)**2/3-(a-b)**2)==0
print("Bad-cell insertion: margin derivative minus 1/3 deficit derivative = (2-a-b)^2/3 + (a-b)^2")

# 2. A missing good-good biclique has BOTH endpoints of zero mass at
# the limiting support. Compute limiting finite changes per w_i*w_j,
# taking the graph BEFORE removing the edge and holding the trial fixed.
rem = (0,-2,-S.Rational(2,3),-6*(G**2)[0,1],-8*(G**3)[0,1])
print("Missing biclique deletion: limiting changes per w_i*w_j:",rem,
      "; certified margin gain:",change(*rem),"; density deficit gain:",2)
assert change(*rem)==S.Rational(2,3)

# 3. Vary the complete tripartite totals themselves (sum fixed at 3).
# The trial h_i=(4-g_i)/3 depends only on the part total g_i.
x,y,z = S.symbols("x y z")
g = [1+z*x,1+z*y,1-z*(x+y)]
h = [(4-gi)/3 for gi in g]
pairs = list(combinations(range(3),2))
m = sum(g[i]*g[j] for i,j in pairs)
p,t,u4 = 2*m,6*S.prod(g),2*m**2
num = 2*sum(g[i]*g[j]*h[i]*h[j] for i,j in pairs)
den = sum(gi*hi**2 for gi,hi in zip(g,h))
def coeff(p,k):
    return S.Poly(p,z).nth(k)
assert all(coeff(p,1)==0 for p in (p,t,u4,num,den))
r2 = (coeff(num,2)-2*coeff(den,2))/coeff(den,0)
f2 = change(0,coeff(p,2),r2,coeff(t,2),coeff(u4,2))
def2 = -coeff(p,2)
print("Changing part totals: quadratic margin and deficit:",S.factor(f2),S.factor(def2),
      "; ratio:",S.cancel(f2/def2))
assert S.cancel(f2/def2)==S.Rational(5,9)
```
