```python
from fractions import Fraction as Q
from collections import Counter

# Use the research log's exact chi_f upper bound and unit-support optimum
# for a 106/49 lift. Test what these force on EVERY facial C15, without
# needing vertex labels or assuming an unscaled (106:49)-coloring.
n, W, A = 15, 106, 49
full = (1 << n) - 1
edges = [(1 << i) | (1 << ((i+1) % n)) for i in range(n)]
rim = [s for s in range(full+1) if all(s & e != e for e in edges)]
print("independent rim masks by size:", sorted(Counter(s.bit_count() for s in rim).items()))

gapmask = []
forced = 0
for i, e in enumerate(edges):
    # Extra weight 1 on each rim vertex except the two endpoints of e.
    bonus = {s: (s & (full ^ e)).bit_count() for s in rim}
    hi = max(bonus.values())
    winners = [s for s in rim if bonus[s] == hi]
    assert hi == 7 and len(winners) == 1
    g, = winners
    assert g.bit_count() == 7 and not g & e
    gapmask.append(g)

    # If g does NOT extend to support score A, integrality bounds its
    # conditional price by A-1; all other conditional prices are <= A.
    cap_if_absent = max(A - int(s == g) + bonus[s] for s in rim)
    augmented_W = W + (full ^ e).bit_count()  # additive even for overlapping supports
    if Q(augmented_W, cap_if_absent) > Q(W, A):
        forced |= 1 << i

assert len(set(gapmask)) == n and forced == full
print("one missing optimal gap would certify chi_f >=", Q(augmented_W, cap_if_absent),
      "> reported", Q(W,A), "by", Q(augmented_W,cap_if_absent)-Q(W,A))
print("forced optimal-gap mask for every such rooted lift:", hex(forced))

def align(s, shift, sign):
    return sum(1 << ((shift + sign*i) % n) for i in range(n) if (s >> i) & 1)

ps = Counter((forced & align(forced,j,d)).bit_count() for j in range(n) for d in (-1,1))
print("intersection size: number of dihedral alignments:", dict(ps))
p, = ps
# Each uncovered edge counted, so all rim vertices receive total rim weight 3.
trial_W = 2*W + n + 2*p
trial_A = max(2*A + 3*s.bit_count() for s in rim)
assert all(2*A + 3*g.bit_count() == trial_A for g in gapmask)
print("proposed weights: W, exact A, 6W-13A:", trial_W, trial_A, 6*trial_W-13*trial_A)

# Exact restricted LP: normalize maximum IS weight to 1. Variables are the
# two support multipliers and 15 individual rim weights. On every gap row
# both conditional prices are exactly A; on all other rows they are <= A.
def row(s):
    return (A,A) + tuple((s >> i) & 1 for i in range(n))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

c = (W,W) + (1,)*n
x = (Q(1,2*A),Q(1,2*A)) + (Q(0),)*n
assert all(dot(row(s),x) <= 1 for s in rim)  # feasible even using upper prices
y = {g: Q(W,n*A) for g in gapmask}           # dual uses ONLY exact price rows
coverage = tuple(sum(y[g]*row(g)[j] for g in y) for j in range(n+2))
assert all(a >= b for a,b in zip(coverage,c))
assert dot(c,x) == sum(y.values())
print("rational LP primal = dual:", dot(c,x),
      "; dual row mass per gap:", next(iter(y.values())),
      "; rim coverage per vertex:", coverage[2],
      "; shortfall from 13/6:", Q(13,6)-dot(c,x))
```
