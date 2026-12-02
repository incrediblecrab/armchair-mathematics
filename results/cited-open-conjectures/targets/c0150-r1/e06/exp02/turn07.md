```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb
import sympy as sp

# Extract the first nonzero term of the same swap determinant at q=1.
# x=1-q, z=q^c, mu(z^j)=x/(1-(1-x)^(j+1)).
# The normalized root-color probability is x*z*A_T(z), with mu(A_T)=1.
z, d, s = sp.symbols("z d s")
def mu0(f):
    return sp.integrate(f, (z, 0, 1))

# Numerator of A_T through x^2: 1 - x*d*z + x^2*N2,
# d = root degree, s = number of vertices at distance two.
h1 = sp.Rational(1,2) - z
N2 = d*(d-1)*z**2/2 - s*z*h1
mean2 = mu0(N2) - d/4  # mu(z) = 1/2 + x/4 + O(x^2)
A2 = sp.expand(N2 - d**2*z/2 + d**2/4 - mean2)
h2 = sp.diff(A2, s)
assert sp.expand(h2 - (z**2-z/2-sp.Rational(1,12))) == 0
h = {1:h1, 2:h2}
coeff = {(i,j):F(-mu0(z*h[i]*h[j])) for i in h for j in h}
print("leading determinant constants -int_0^1 z*h_i*h_j dz:", coeff)

def hub(*t):
    return tuple(sorted(t))

def ds(t):
    return len(t), sum(map(len,t))

def context_signature(c,e):
    (dc,sc),(de,se) = ds(c),ds(e)
    if dc != de:
        return 1, dc-de
    if sc != se:
        return 2, sc-se

def bundle_signature(P,Q):
    assert len(P) == len(Q)
    dp = sorted(len(t) for t in P)
    dq = sorted(len(t) for t in Q)
    if sum(dp) != sum(dq):
        return 1, sum(dp)-sum(dq)
    ds2 = sum(ds(t)[1] for t in P)-sum(ds(t)[1] for t in Q)
    if dp == dq and ds2:
        return 2, ds2

def prediction(c,e,P,Q):
    i,a = context_signature(c,e)
    j,b = bundle_signature(P,Q)
    return 1+i+j, a*b*coeff[i,j]

def join(a,b):
    return hub(*a,b)

# Independent check using actual whole trees and edge inclusion-exclusion.
# In x^n S_T each retained edge contributes a power of x; only subsets
# of at most k edges matter for [x^k], independent of the total order.
@cache
def component_factor(n,k):
    den = [F((-1)**i * comb(n,i+1)) if i < n else F(0) for i in range(k+1)]
    a = [1/den[0]]
    for i in range(1,k+1):
        a.append(-sum(den[j]*a[i-j] for j in range(1,i+1))/den[0])
    return tuple(a)

@cache
def forest_factor(part,k):
    a = [F(1)]+[F(0)]*k
    for v in part:
        f = component_factor(v,k)
        a = [sum(a[i-j]*f[j] for j in range(i+1)) for i in range(k+1)]
    return a

def normalized(t,k):
    edges = []
    def walk(v,T):
        for u in T:
            w = len(edges)+1
            edges.append((v,w))
            walk(w,u)
    walk(0,t)
    ans = [F(0)]*(k+1)
    for r in range(k+1):
        hist = Counter()
        for subset in combinations(edges,r):
            parent = {}
            def find(u):
                while parent[u] != u:
                    u = parent[u]
                return u
            for u,v in subset:
                parent.setdefault(u,u)
                parent.setdefault(v,v)
                parent[find(u)] = find(v)
            part = tuple(sorted(Counter(find(u) for u in parent).values()))
            hist[part] += 1
        for part,count in hist.items():
            f = forest_factor(part,k-r)
            for i,y in enumerate(f):
                ans[r+i] += (-1)**r*count*y
    return ans

leaf = ()
end2 = hub(leaf)
end3,mid3 = hub(end2),hub(leaf,leaf)
end4,inner4 = hub(end3),hub(leaf,end2)
center4,leaf4 = hub(leaf,leaf,leaf),hub(mid3)
P,Q = (end3,center4),(mid3,leaf4)
P2,Q2 = (end3,inner4),(mid3,end4)
for c,e,A,B in [(center4,end4,P,Q),(end3,leaf4,P,Q),
                (mid3,end3,(end3,),(leaf4,)),(end3,leaf4,(end3,),(leaf4,)),
                (mid3,end3,P2,Q2),(end3,leaf4,P2,Q2)]:
    degree, expected = prediction(c,e,A,B)
    before = join(hub(*c,*A),hub(*e,*B))
    after = join(hub(*c,*B),hub(*e,*A))
    diff = [u-v for u,v in zip(normalized(before,degree),normalized(after,degree))]
    assert diff == [0]*degree + [expected]
    print("whole-tree IE check: context/bundle signatures, vanishing order, leading coefficient:",
          context_signature(c,e),bundle_signature(A,B),degree,str(diff[-1]))

# How much of the finite searches does the all-orders obstruction explain?
kids, sizes = [()], [1]
lo, hi = {1:0}, {1:1}
for n in range(2,16):
    lo[n] = len(kids)
    for b in range(1,n):
        for t in range(lo[n-b],hi[n-b]):
            start = max(lo[b],kids[t][-1] if kids[t] else 0)
            for u in range(start,hi[b]):
                kids.append(kids[t]+(u,))
                sizes.append(n)
    hi[n] = len(kids)
H = len(kids)
assert H == 141083
def sig(t):
    return len(kids[t]), sum(len(kids[u]) for u in kids[t])
def pair_classes(hist):
    total = comb(sum(hist.values()),2)
    by_degree = Counter()
    for (a,b),m in hist.items():
        by_degree[a] += m
    same1 = sum(comb(n,2) for n in by_degree.values())
    same2 = sum(comb(n,2) for n in hist.values())
    return total-same1,same1-same2,same2

classes = pair_classes(Counter(sig(t) for t in range(H)))
print("all context pairs: unequal degree; equal degree/unequal second sphere; equal both:",classes)
by_n = {n:pair_classes(Counter(sig(t) for t in range(lo[n],hi[n]))) for n in range(1,16)}
for hsize in range(14,19):
    tally = Counter()
    for b in range(3,hsize//2+1):
        for i,x in enumerate(by_n[hsize-b],1):
            for j,y in enumerate(by_n[b],1):
                tally[1+i+j if max(i,j)<=2 else 'unresolved'] += x*y
    print("four-block order",2*hsize,"first power of 1-q in normalized difference:",dict(tally))

idx = {c:t for t,c in enumerate(kids[:hi[6]])}
@cache
def free(t):
    if not kids[t] or 2*sizes[kids[t][-1]] < sizes[t]:
        return t
    u = kids[t][-1]
    moved = idx[tuple(sorted(kids[u]+(idx[kids[t][:-1]],)))]
    return min(t,moved) if 2*sizes[u] == sizes[t] else free(moved)
@cache
def shape(t):
    return hub(*(shape(u) for u in kids[t]))
species = defaultdict(list)
for t in range(hi[6]):
    species[free(t)].append(t)
movable = sorted(t for g in species.values() if len(g)>1 for t in g)
inventory = defaultdict(list)
for u,v in combinations_with_replacement(movable,2):
    inventory[tuple(sorted((free(u),free(v))))].append((u,v))
bundle_classes = Counter()
for g in inventory.values():
    for A,B in combinations(g,2):
        if set(A).isdisjoint(B):
            r = bundle_signature(tuple(map(shape,A)),tuple(map(shape,B)))
            bundle_classes[r[0] if r else None] += 1
assert sum(bundle_classes.values()) == 1504
print("two-limb bundle pairs: distinct degree sum (1), same degree multiset/unequal second-sphere sum (2), unresolved:",dict(bundle_classes))
print("of 14968012398112 generalized swaps, certified by the all-orders obstruction:",
      sum(classes[:2])*(bundle_classes[1]+bundle_classes[2]))
```
