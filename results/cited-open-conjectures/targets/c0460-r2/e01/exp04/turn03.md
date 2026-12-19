```python
from collections import Counter
from itertools import product
import networkx as nx
import sympy as sp

# Removing an entire tip bag cannot increase R, even at a junction of
# arbitrarily high degree. B is its parent's bag size, S the parent's degree
# after removal, L the removed bag size. Every surviving neighbor has degree
# >= B. Write a=sqrt(S+L), b=sqrt(S). The following is the lost tip weight
# minus an upper bound on the increase of all surviving incident weights.
a, b, B = sp.symbols("a b B", positive=True)
loss = sp.sqrt(B)*(a*a-b*b)/a
increase_bound = sp.sqrt(B)*b*b*(1/b-1/a)
assert sp.simplify(loss-increase_bound-sp.sqrt(B)*(a-b)) == 0
print("Tip removal: exact decrement lower bound sqrt(B)*(sqrt(S+L)-sqrt(S)) > 0.")

# If keeping just one longest arm at each root loses radius, test whether
# two arms at one root then witness rad = ceil(diam/2). In that case the
# paper's diameter bound already excludes a counterexample for every blow-up.
def build(arms):
    g = nx.cycle_graph(len(arms))
    for root, lengths in enumerate(arms):
        for length in lengths:
            nx.add_path(g, [root] + list(range(len(g), len(g)+length)))
    return g

def canonical(arms):
    rev = arms[::-1]
    return min(w[i:]+w[:i] for w in (arms,rev) for i in range(len(w)))

options = ((), (1,), (3,), (1,2), (2,4), (5,6), (1,1,7))
for k in (3,4,5):
    counts = Counter()
    witness = None
    for arms in product(options, repeat=k):
        if canonical(arms) != arms:
            continue
        g = build(arms)
        core = build(tuple((max(ls),) if ls else () for ls in arms))
        e = nx.eccentricity(g)
        r, d, rc = min(e.values()), max(e.values()), nx.radius(core)
        assert r >= rc
        if r == rc:
            counts["radius preserved"] += 1
        else:
            assert r == (d+1)//2
            assert any(len(ls)>=2 and sum(sorted(ls)[-2:])==d for ls in arms)
            counts["same-root diametral tips"] += 1
            if witness is None:
                witness = (arms, rc, r, d)
        # Exact unit-bag margin on the pruned subcubic quotient:
        # n-2R = sum over edges of squared inverse-square-root differences.
        m = sum(bool(ls) for ls in arms)
        if m:
            assert 2*(rc-1) <= len(core)-m
            assert sum(core.degree(x)!=core.degree(y) for x,y in core.edges) <= 4*m
        else:
            assert 2*rc <= len(core)
    print("cycle", k, dict(counts), "example (arms, pruned rad, rad, diam)", witness)

factor = sp.simplify((1-4*(1-1/sp.sqrt(3))**2)/2)
assert factor.is_positive
print("Certified subcubic margin lower bound per nonempty tail:", factor)

# Normalize the exact symmetric formula and its minimum on t >= s+2, s >= 1.
s, t = sp.symbols("s t", integer=True, positive=True)
margin = (6*s+3*t-12)/2 + 3/sp.sqrt(2) + 9/sp.sqrt(6) - (2*s+t) + 1
print("Symmetric all-unit margin:", sp.expand(margin),
      "minimum:", sp.simplify(margin.subs({s:1,t:3})))
```
