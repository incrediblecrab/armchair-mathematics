```python
from itertools import combinations_with_replacement
from math import comb, isqrt, prod
import networkx as nx

# A uniform certificate is needed: six branch vertices do not bound the
# number of kernel links. A = simple graph of direct branch-branch edges,
# a = |E(A)|, c = components(A), D = maximum degree in the expanded graph.
atlas = [A for A in nx.graph_atlas_g() if 1 <= len(A) <= 6]
shape_max = max(A.number_of_edges() + 3*(nx.number_connected_components(A)-1)
                for A in atlas)
assert shape_max == 15
print("Direct-edge graphs checked:", len(atlas), "max a+3(c-1):", shape_max)

# Let p,b,z count pendant links, nonloop indirect branch-branch links,
# and loops. Put x=p+b+2z. A spanning tree can keep a forest of A and
# c-1 indirect links. Each other indirect link supplies at least one leaf,
# each loop two, each pendant one. A maximum-degree star also extends to
# a spanning tree. Thus L-2 >= max(x-c-1,D-2).
#
# An edge-degree count bounds Q by alpha*p + beta*(b+z) + gamma*a,
# where alpha=(1-1/sqrt(D))^2, beta=(1-sqrt(2/D))^2,
# gamma=(1/sqrt(3)-1/sqrt(D))^2. A subdivided pendant only reduces
# its contribution, because 1/sqrt(2) lies between the endpoint values.
# Since b>=c-1 and alpha>=beta, Q <= alpha*x-(alpha-beta)*(c-1)+gamma*a.
# The resulting slack bound is minimized over x at x=D+c-1, giving
# 2sqrt(D)-3-beta*(c-1)-gamma*a. Since 3gamma<=beta, it suffices to
# certify F(D)=2sqrt(D)-3-5beta>0. For D>=25, already F(D)>=2.
S = 10**12
def sqrt_interval(n, d=1):
    f = isqrt(n*S*S//d)
    return f, f + (f*f*d != n*S*S)

bounds = []
for D in range(3,25):
    t,T = sqrt_interval(D)
    u,U = sqrt_interval(2,D)
    lo = (2*t-3*S)*S - 5*(S-u)**2
    hi = (2*T-3*S)*S - 5*(S-U)**2
    assert 100*lo > 29*S*S
    bounds.append((lo,hi,D))
lo,hi,D = min(bounds)
print("D=3..24: least lower bound at D =", D,
      "F(D) enclosure numerators:", (lo,hi), "denominator:", S*S,
      "lower bound for D>=25: 2")

# Count reduced expansions by kernel size through the first size at which
# six branches occur. Burnside counts length assignments without visiting
# many isomorphic copies. The uniform certificate applies to every orbit.
def cycle_reps(perm):
    seen = set()
    reps = []
    for i in range(len(perm)):
        if i not in seen:
            reps.append(i)
            j = i
            while j not in seen:
                seen.add(j)
                j = perm[j]
    return tuple(reps)

skeletons = []
for A in atlas:
    if not nx.is_connected(A) or A.number_of_edges()>9:
        continue
    h = len(A)
    edges = tuple(sorted(tuple(sorted(e)) for e in A.edges()))
    index = {e:i for i,e in enumerate(edges)}
    actions = []
    for f in nx.isomorphism.GraphMatcher(A,A).isomorphisms_iter():
        p = tuple(f[i] for i in range(h))
        slots = p + tuple(h+i for i in p) + tuple(
            2*h+index[tuple(sorted((p[i],p[j])))] for i,j in edges)
        actions.append((slots,cycle_reps(slots)))
    skeletons.append((h,edges,tuple(A.degree(i) for i in range(h)),actions))

previous = {2:(2,9),3:(6,51),4:(14,279),5:(39,1829),6:(117,13797)}
for k in range(2,10):
    by_h = {}
    for h,edges,base,actions in skeletons:
        e = len(edges)
        if e>k or 3*h>2*k:
            continue
        nk = ng = 0
        for extra in combinations_with_replacement(range(2*h+e),k-e):
            # Each pendant uses one branch incidence, not two.
            if sum(s<h for s in extra)>2*k-3*h:
                continue
            v = [0]*(2*h+e)
            for s in extra:
                v[s] += 1
            d = [base[i]+v[i]+2*v[h+i] for i in range(h)]
            for q,(i,j) in enumerate(edges,2*h):
                d[i] += v[q]
                d[j] += v[q]
            if min(d)<3:
                continue
            v = tuple(v)
            stabilizer = []
            for slots,reps in actions:
                image = tuple(v[j] for j in slots)
                if image<v:
                    break
                if image==v:
                    stabilizer.append(reps)
            else:
                nk += 1
                ways = (tuple(comb(t+2,2) for t in v[:h]) +
                        tuple(t+1 for t in v[h:2*h]) +
                        tuple(2*(t+1)+1 for t in v[2*h:]))
                fixed = sum(prod(ways[j] for j in reps) for reps in stabilizer)
                assert fixed % len(stabilizer) == 0
                ng += fixed//len(stabilizer)
        if nk:
            n0,g0 = by_h.get(h,(0,0))
            by_h[h] = (n0+nk,g0+ng)
    total = tuple(map(sum,zip(*by_h.values())))
    if k in previous:
        assert total == previous[k], (k,total,previous[k])
    print("links", k, "(kernels, reduced graphs)", total,
          "by branch count", sorted(by_h.items()), flush=True)
```
