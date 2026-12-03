```python
from collections import Counter
from itertools import product
import networkx as nx
import sympy as sp

# Strengthen the family certificate to R >= rad. For a nonempty collection
# of a distinct-root tails, with n quotient vertices and radius r:
# (i) deleting all tips gives 2(r-1) <= n-a;
# (ii) cutting a cycle edge not incident with one chosen junction leaves a
# spanning tree of degree >=3, hence diameter <= n-2 and 2r <= n-1.
# Use (ii) for a=1,2 and (i) for a>=3, with n-2R <= a*A from turn 4.
A = sp.expand(2*(1/sp.sqrt(2)-1/sp.sqrt(3))**2 + (1-1/sp.sqrt(3))**2)
gap = sp.simplify((1-3*A)/2)
assert gap.is_positive and (1-A).is_positive
print("Distinct-root unit quotient with >=1 tail: R-rad >=", gap)

# If pruning repeated roots loses radius, we will only need a cycle and
# its two longest arms at one root, both of length >=2. Extend the turn-4
# derivative certificate to exactly this quotient, whose maximum degree is 4.
B, Z, K = sp.symbols("B Z K", positive=True)
assert sp.simplify(2*Z + K*B/8 - sp.sqrt(K*B*Z)
                   - (sp.sqrt(2*Z)-sp.sqrt(K*B/8))**2) == 0
# At a minimizer choose nonunit x minimizing D_x/b_x, B=b_x. Then D_x<=4B.
# If b_z D_x/D_z <= K B, the bracket summand for z is >= -K B/8.
# At y of degree <=2: at most one other z, K=4. At the degree-4
# junction: all its neighbors z have degree >=2, so K=2 (K=1 if nonunit).
for num_others, Kval in [(1,4), (3,2)]:
    lower = sp.simplify(B-num_others*Kval*B/8)
    assert lower.is_positive
    print("Two-arm reduction: derivative bracket lower bound", lower)

def quotient(arms):
    g = nx.cycle_graph(len(arms))
    for root, ls in enumerate(arms):
        for t in ls:
            nx.add_path(g, [root] + list(range(len(g), len(g)+t)))
    return g

def arm_radius(length, outside):
    # Minimize max(length-j, outside+j) over 0 <= j <= length.
    return max(outside, (length+outside+1)//2)

def canonical(a):
    return min(w[i:]+w[:i] for w in (a,a[::-1]) for i in range(len(w)))

options = ((), (1,), (4,), (1,3), (3,5), (2,6,7))
for c in (3,4,5):
    counts = Counter()
    for arms in product(options, repeat=c):
        if canonical(arms) != arms:
            continue
        L = [max(ls, default=0) for ls in arms]
        J = [ls[-2] if len(ls)>=2 else 0 for ls in arms]
        H = [max([c//2]+[min((i-j)%c,(j-i)%c)+L[j]
                          for j in range(c) if j!=i]) for i in range(c)]
        short = [arm_radius(L[i], H[i]) for i in range(c)]
        full = [arm_radius(L[i], max(H[i], J[i])) for i in range(c)]
        rc, r = min(short), min(full)
        assert r == nx.radius(quotient(arms))
        if rc == r:
            a = sum(t>0 for t in L)
            if a:
                n = c+sum(L)
                assert 2*r <= n-1 and 2*(r-1) <= n-a
            counts["radius preserved"] += 1
        else:
            i = short.index(rc)
            assert L[i] >= J[i] > H[i] >= 1
            assert r == (L[i]+J[i]+1)//2
            # All other arms can be removed tip by tip, which only lowers R.
            keep = tuple((J[i],L[i]) if j==i else () for j in range(c))
            g = quotient(keep)
            hist = Counter(g.degree(x)*g.degree(y) for x,y in g.edges)
            assert hist == Counter({2:2, 8:4, 4:len(g)-6})
            counts["two arms certify full radius"] += 1
    print("cycle", c, dict(counts))

# Reduced R=(c+L+J-6)/2 + 2sqrt(2). Subtract ceil((L+J)/2),
# using c>=3. Thus repeated roots do not require any general diameter theorem.
two_arm_gap = 2*sp.sqrt(2)-2
assert (two_arm_gap-gap).is_positive
print("Radius-changing two-arm reduction: R-rad >=", two_arm_gap)

# Last metric exception: quotient radius 1 but expanded radius 2. For order
# >=5 the paper's sqrt(n-1) bound already gives R>=2. Check all smaller
# cycle-with-arms blow-ups directly, including ones without tails.
seen = Counter()
for arms in [((),(),()), ((1,),(),()), ((),(),(),())]:
    q = quotient(arms)
    for b in product((1,2), repeat=len(q)):
        if sum(b)>4:
            continue
        g = nx.Graph()
        for x,y in q.edges:
            g.add_edges_from(((x,i),(y,j)) for i in range(b[x]) for j in range(b[y]))
        r = nx.radius(g)
        R = sum(1/sp.sqrt(g.degree(x)*g.degree(y)) for x,y in g.edges)
        assert sp.simplify(R-r).is_nonnegative
        seen[nx.radius(q),r] += 1
print("Orders <=4: (quotient radius, expanded radius) counts", dict(seen))
```
