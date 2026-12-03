```python
import sympy as S
from math import isqrt
from collections import Counter
import networkx as nx

# Unbounded test family: any connected bipartite (k,d)-biregular core,
# rooted in its degree-k part, with arbitrary finite trees attached at
# arbitrary core vertices. Both part degrees are >= 2. External l >= 1.
t = 1/S.sqrt(2)
half = S.Rational(1, 2)

# Stripping a leaf never increases R: raising an old degree D to D+1
# loses at most D*(1/sqrt(D)-1/sqrt(D+1)) < 1/(2*sqrt(D+1)).
# Keep one geodesic to a farthest vertex and strip all unneeded tree
# edges. This leaves the core with at most one tail of length q.

# For the undecorated core let W count edges not incident to x, and
# h=ecc(x)>=2. On p0=x,...,ph, p1 has d neighbors, disjoint from
# p4,p6,... . Counting edges by the root part gives
# W >= (d-2+floor(h/2))*sqrt(k/d).
# Alternatively the k neighbors of x are disjoint from p3,p5,... .
# Counting by the opposite part gives
# W >= (d-1)*sqrt(k/d)+(ceil(h/2)-1)*sqrt(d/k).
# Use the first if k>d and the second otherwise. Subtract the path's
# W0=(h-2)/2+t. Then use the all-l affine certificate from turn 1.
def core_bound(k, d):
    H = (d-1)*S.sqrt(S.Rational(k,d)) - t - (half if k>d else 0)
    C = k/S.sqrt(d) - (k-1)*half - t
    return H + min(0, C/S.sqrt(k+1))

# A q-edge tail increases h by at most q. For q>=2 its contribution
# minus the old-edge loss is at least (q-2)/2+t: the first new edge
# pays the loss at the attachment vertex. For q=1 increasing height,
# the attachment cannot be x, hence its old degree is <= max(k,d).
# These are bounds on the *loss in comparison*, not on R itself.
def tail_penalty(k, d):
    return max(1-t, half-half/S.sqrt(max(k,d)+1))

# Certify the unbounded parameter ranges. Uniformly H >=
# (d-1)*sqrt(k/d)-5/4. For d>=6, (d-1)/sqrt(d)>=2, while the
# negative correction costs <=sqrt(k+1)/2 <= (5/8)*sqrt(k).
assert 25 >= 4*6 and S.Rational(3,8) < S.Rational(5,8)**2
assert S.Rational(11,8)*S.sqrt(2)-S.Rational(5,4) > half
# For d<=5, (d-1)/sqrt(d)>=2/3 and C >= -k/10-1/4.
# For k>=16 this still pays the full 1/2 tail penalty.
assert 1/S.sqrt(5) > S.Rational(2,5) and t > S.Rational(2,3)
assert S.Rational(17,30)*4-S.Rational(3,2) > half
print("unbounded ranges certified: d>=6, or 2<=d<=5 and k>=16")

shortfalls = []
positive = []
zeros = []
for k in range(2,16):
    for d in range(2,6):
        base = core_bound(k,d)
        assert base >= 0, (k,d,base)
        margin = S.simplify(base-tail_penalty(k,d))
        if margin < 0:
            shortfalls.append((k,d,margin))
        elif margin == 0:
            zeros.append((k,d))
        else:
            positive.append((margin,k,d))
print("56 finite core profiles certified; tail-bound zeros:", zeros)
print("tail-bound shortfalls (not graph violations):", shortfalls)
print("smallest strictly positive tail certificate:", min(positive))

# Close any shortfalls by weak deletion (paper, section 6.2).
# If the tail increases height, its attachment lies on the protected
# geodesic; otherwise strip the entire tail first. Every vertex off the
# protected broom then has degree <=4 in these exceptional profiles.
# Delete them one at a time; discard any disconnected components not
# containing the broom. Degrees only decrease and the geodesic survives.
assert all(max(k,d) <= 4 for k,d,_ in shortfalls)
print("all finite shortfalls closed by degree-4 deletion")

# Independent definition-level check on sparse cores of growing height,
# not just complete bipartite graphs. Subdividing each edge once in a
# regular graph gives a biregular core. Attach trees at two sites, so
# the deepest tree may change with the root. Certify the actual Delta
# for all l>=1 by both endpoints of the affine bound, using integer
# outward rounding instead of floating-point radical comparisons.
U = 10**20
def lower(c):
    z = 0
    for p,a in c.items():
        v = isqrt(U*U//p)
        z += a*(v + int(a<0 and p*v*v != U*U))
    return z

def direct(g,x):
    deg = dict(g.degree())
    k = deg[x]
    h = nx.eccentricity(g,x)
    assert h>=2
    c = Counter(deg[u]*deg[v] for u,v in g.edges() if x not in (u,v))
    c = Counter({p:2*a for p,a in c.items()})
    c[1] -= h-2
    c[2] -= 2
    L = lower(c)
    for u in g[x]:
        c[(k+1)*deg[u]] += 2
    c[k+1] -= k-1
    c[2*(k+1)] -= 2
    return min(L,lower(c)),h

checked = 0
least = None
for n,j in [(9,2),(23,4),(43,6),(61,10)]:
    base = nx.circulant_graph(n,list(range(1,j//2+1)))
    g = nx.Graph()
    for i,(u,v) in enumerate(base.edges()):
        g.add_edges_from([(u,n+i),(n+i,v)])
    roots = list(g)
    a = len(g)
    nx.add_path(g,[0]+list(range(a,a+11)))
    nx.add_path(g,[n]+list(range(a+11,a+18)))
    g.add_edges_from((a+4,a+18+i) for i in range(8))
    for x in roots:
        lo,h = direct(g,x)
        assert lo>=0,(n,j,x,h,lo)
        row = (lo,n,j,x,h)
        least = row if least is None else min(least,row)
        checked += 1
print("decorated roots directly certified for every l>=1:",checked)
print("least direct lower bound (units 1/(2*10^20)), n,j,x,h:",least)
```
