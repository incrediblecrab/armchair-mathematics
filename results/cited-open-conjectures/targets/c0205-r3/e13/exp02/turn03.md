```python
from itertools import combinations, product
from collections import Counter

# Independent of SAT: enumerate necessary projections of a sole-crossing
# partition for each B->A arc. On the B side, only rows on its tail shore
# are enumerated. Unknown rows are given extra freedom, not restrictions.
I = frozenset(range(8))
G = (0,0,1,1,1,2,2,2)
pairs = ((0,2),(1,5),(2,0),(5,1))
J = frozenset(i for i,j in pairs)
H = ([(8+i,j) for i,j in pairs] + [(8+i,16+G[i]) for i in I]
     + [(16+G[i],i) for i in I])
assert set(pairs) == {(j,i) for i,j in pairs}  # converse exchanges A,B
def subsets(X,k):
    return map(frozenset,combinations(sorted(X),k))

# If A intersects U and B intersects W, A∩U needs 3 exit vertices
# and B∩W needs 3 entry vertices. Neither demand can use the B->A arc.
# The separate capacities are |S_A|+|U_Z|+|S_Z| and |S_B|+|W_Z|+|S_Z|.
capacities = []
for sa,sb,sz in product(range(3),repeat=3):
    if sa+sb+sz <= 2:
        for uz in range(4-sz):
            wz = 3-sz-uz
            capacities.append((sa+uz+sz, sb+wz+sz))
print("mixed: maximum capacity sum",max(a+b for a,b in capacities),
      "allocations meeting both demands",sum(a>=3 and b>=3 for a,b in capacities))

def matching_upper(known):
    for k in range(min(3,len(known)),0,-1):
        for es in combinations(known,k):
            if len({a for a,b in es}) == len({b for a,b in es}) == k:
                return k
    return 0

def test(i,j):
    e = (8+i,j)
    cnt = Counter()
    for size in range(1,9):
        for X in subsets(I,size):
            if i not in X:
                continue
            # First allow A-free U to include one or more portals.
            for nz in (1,2,3):
                for L in combinations(range(16,19),nz):
                    U = {8+b for b in X}|set(L)
                    S0 = {v for u,v in H if u in U and v not in U and (u,v)!=e}
                    if j in S0 or len(S0)>2:
                        continue
                    assert len(S0)==2   # any portal has >=2 distinct heads in A
                    cnt['portal fixed-edge projections'] += 1
                    if all(sum(8+c in U|S0 for c in I-{b}) >= 3-(b in J) for b in X):
                        cnt['portal projections with row capacity'] += 1

            # Now U consists only of the B vertices indexed by X. R is
            # exactly the set of B heads outside X reached from X.
            fixed = len({G[b] for b in X}) + len(X&J)-1
            for r in range(3-fixed):
                for R in subsets(I-X,r):
                    cnt['pure (X,R)'] += 1
                    if not all(len(X)-1+r >= 3-(b in J) for b in X):
                        continue
                    # If R is empty, the number of arcs entering X equals
                    # |X∩J| by indegree balance, so must be at least three.
                    if not R and len(X&J)<3:
                        continue
                    cnt['pure after row and closed-set bounds'] += 1
                    for Q in subsets(I,4):  # B sink
                        slots = len(Q&J)
                        # Exactly 'slots' external arcs enter Q, by balance.
                        if slots<3:
                            continue
                        choices = []
                        for b in sorted(X):
                            allowed = ((X|R)-{b}) & (Q if b in Q else I)
                            choices.append(list(subsets(allowed,3-(b in J))))
                        for selection in product(*choices):
                            if frozenset().union(*selection)-X != R:
                                continue
                            known = [(b,c) for b,row in zip(sorted(X),selection)
                                     if b not in Q for c in row&Q]
                            cnt['sink-compatible row projections'] += 1
                            # External arcs entering Q must contain a matching
                            # of size 3: a cover of size <=2 separates what
                            # remains of Q from vertices outside Q. At least
                            # 3 of the 4 light z->B arcs enter the B source,
                            # so at most 1 unknown portal arc can enter Q.
                            extra = min(slots-len(known),len(I-(X|Q))+1)
                            if extra>=0 and matching_upper(known)+extra>=3:
                                cnt['survivors'] += 1
    print((i,j), dict(cnt), "surviving portal/pure",
          (cnt['portal projections with row capacity'],cnt['survivors']))
    return cnt['portal projections with row capacity']+cnt['survivors']

assert sum(test(i,j) for i,j in pairs)==0
print("Converse gives the same exclusion for B-free W. No B->A arc can be critical.")
```
