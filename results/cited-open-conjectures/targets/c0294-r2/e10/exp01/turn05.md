```python
from itertools import product, combinations
from collections import Counter
from math import comb

# A cut is A -> B after deleting T. Charge indegrees on A and
# outdegrees on B. Nonnegative excess over the two capacities cannot
# be paid by the same exceptional semidegree-4 vertex.
def internal(a):
    return comb(sum(a), 2) - sum(comb(z, 2) for z in a)

def capacity(a, t):
    return internal(a) + sum(a)*sum(t) - sum(x*y for x,y in zip(a,t))

def viable(a, b, t, loc):
    # v has indegree 2 and outdegree 10 (not just semidegree 2).
    h, j = sum(a), sum(b)
    da = max(0, 5*h - 3*(loc == 0) - capacity(a,t))
    db = max(0, 5*j + 5*(loc == 1) - capacity(b,t))
    return da <= h-(loc == 0) and db <= j-(loc == 1) and da+db <= 2

def cut_test(I):
    counts, live, cuts = Counter(), Counter(), set()
    for t in product(range(3), repeat=5):
        d = sum(t)
        if d > 2:
            continue
        for a in product(*(range(4-x) for x in t)):
            b = tuple(3-x-y for x,y in zip(a,t))
            if not min(sum(a),sum(b)):
                continue
            for loc,c in enumerate((a,b,t)):
                if not c[0]:
                    continue
                counts[d] += 1
                if not viable(a,b,t,loc):
                    continue
                # Actual neighbors of v must fit the directed cut.
                # If v is in A, no member of I is in B. If in B,
                # every vertex outside class 0 in A must belong to I.
                if loc == 0 and any(b[i]+I[i] > 3 for i in range(1,5)):
                    continue
                if loc == 1 and any(a[i] > I[i] for i in range(1,5)):
                    continue
                live[d] += 1
                cuts.add((d,sum(a),sum(b),loc,t))
    return dict(sorted(counts.items())),dict(sorted(live.items())),sorted(cuts)

for case,I in [('same',(0,2,0,0,0)),('different',(0,1,1,0,0))]:
    counts,live,cuts = cut_test(I)
    print(case, 'cut profiles checked by deletion size:',counts,
          'surviving:',live,'(del,|A|,|B|,v location,T):',cuts)
    assert cuts == [(2,1,12,0,I)]

# Separately enumerate Hall obstructions for the arc bipartite matching.
# For S deficient, let J=S\N+(S), K=N+(S)\S, U=S intersect N+(S),
# W=V\(S union N+(S)). J is independent, |J|>|K|, and every
# cross-class arc between W,J,U follows the order W -> J -> U.
# Any partition (A,B) into a prefix and suffix of this order, with
# J split arbitrarily, is therefore a cut after deleting K.
# Seek a cut with both sides >=2 (or any nontrivial cut if |K|<2).
hall = Counter()
for j in range(1,4):
    for k in range(j):
        for w in range(16-j-k):
            u = 15-j-k-w
            witnesses = [(w+i,j-i+u) for i in range(j+1)
                         if min(w+i,j-i+u) >= (2 if k==2 else 1)]
            assert witnesses, (j,k,w,u)
            hall[j,k] += 1
print('Hall-deficient size profiles excluded by the checked cuts:',sorted(hall.items()))

# Check the weaker obstruction in which back arcs across a cycle-factor
# partition B -> A are only allowed when successor(x) and predecessor(y)
# have the same class. This check is conditional on that structural
# property; a general pair of unspliceable cycles need not satisfy it.
# Since the successor and predecessor maps permute their respective
# sides, at most sum(a_i*b_i) back arcs are possible. Moreover each
# vertex has >=1 internal in- and out-arc on its factor cycle.
survivors = []
for a in product(range(4),repeat=5):
    b = tuple(3-x for x in a)
    if min(sum(a),sum(b)) < 3:
        continue
    back = sum(x*y for x,y in zip(a,b))
    for loc,c in enumerate((a,b)):
        if not c[0]:
            continue
        da = max(0,5*sum(a)-3*(loc==0)-internal(a)-back)
        db = max(0,5*sum(b)+5*(loc==1)-internal(b)-back)
        if da+db <= 2:
            survivors.append((a,b,loc,da,db))
print('cycle-factor back-arc capacity survivors:',survivors)
for a,b,loc,da,db in survivors:
    assert loc == 0 and a == (1,)*5 and b == (2,)*5 and da == 2
    # All ten possible back arcs are needed to meet A's indegree sum.
    # In particular v receives two from B (the predecessor of v has
    # two class-mates in B), plus its factor-cycle predecessor in A.
    back = sum(x*y for x,y in zip(a,b))
    assert internal(a)+back == 2+4+4+5+5
    assert min(b)+1 > 2
print('conditional cycle-factor obstruction survivors after vertex bound: 0')
```
