```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Gap g runs clockwise from anchor g to anchor g+1. Ranks at z are
# longest increasing blue path orders in N(z), read starting just after z.
# The other three anchors force ranks 1,2,3. Refine each contact mask by
# every rank assignment consistent with its blue edges to those anchors.
types = []
for g, mask in product(range(4), range(16)):
    sees = tuple(bool(mask >> z & 1) for z in range(4))
    if sees[g] and sees[(g+1) % 4]:
        continue
    choices = []
    for z in range(4):
        if not sees[z]:
            choices.append([0])
            continue
        t = (g-z) % 4  # number of other anchors preceding x in N(z)
        choices.append([r for r in (1, 2, 3) if all(
            not sees[(z+j) % 4] or (j < r if j <= t else r < j)
            for j in (1, 2, 3))])
    types.extend((g, mask, rs) for rs in product(*choices))
G = np.array([t[0] for t in types])
M = np.array([t[1] for t in types])
R = np.array([t[2] for t in types])
T = len(types)
print("ranked outsider types:", T, "per gap:", sorted(Counter(G).items()))

# In each N(z), any nonincreasing sequence of ranks is a red clique.
# Choose one rank per segment, nonincreasing across the seven segments:
# gap, anchor, gap, anchor, gap, anchor, gap. Count all matching vertices.
base = {}
def bound(row, rhs):
    key = tuple(map(int, row))
    base[key] = min(base.get(key, rhs), rhs)
for z in range(4):
    for seq in combinations_with_replacement((3, 2, 1), 7):
        row = (R[:, z] == np.array(seq)[2*((G-z) % 4)])
        fixed = sum(seq[2*j-1] == j for j in (1, 2, 3))
        bound(row, 9-fixed)
for i in range(4):
    # Three-contact outsiders missing i make a red clique with i, including
    # those on opposite sides of i: in the five-perimeter test, use their
    # common triangle and, if necessary, an edge between the outsiders.
    # Check that every blue pair of these outsiders indeed closes a C5.
    for a, b in product((i, (i-1) % 4), repeat=2):
        vs = sorted([2*j for j in range(4)] + [2*a+0.5, 2*b+1])
        def blue(x, y):
            return 2*i not in (x,y) or (x % 2 == 0 and y % 2 == 0)
        assert any(all(blue(q[j], q[(j+1) % 5]) for j in range(5))
                   for q in combinations(vs, 5))
    bound(M == (15 ^ (1 << i)), 8)

A0 = np.array(list(base), dtype=np.int64)
b0 = np.array(list(base.values()), dtype=np.int64)
contacts = np.array([(M >> z) & 1 for z in range(4)])
placements = np.array([a for a in combinations(range(40), 4)
                        if a <= tuple(39-j for j in a[::-1])])
gaps = np.column_stack((np.diff(placements, axis=1)-1,
                        placements[:,0]+39-placements[:,3]))
old_union = np.zeros(len(gaps), bool)
new_union = old_union.copy()
# Quotient only the cyclic NECESSARY inequalities by anchor relabeling.
# Apply their transported forms to the actual sorted placements afterward.
for hi0 in ((0,1), (0,2)):
    d = np.array([24+(z in hi0) for z in range(4)])
    A = np.vstack([A0, contacts, -contacts])
    b = np.r_[b0, [22]*4, 3-d]
    As = csr_matrix(A)
    eq = np.ones((1,T))
    def upper(c):
        sol = linprog(-c, A_ub=As, b_ub=b, A_eq=eq, b_eq=[36],
                      bounds=(0,None), method='highs')
        assert sol.success, sol.message
        # Independently certify the integer upper bound using ONLY integer
        # arithmetic: count vector x>=0, A*x<=b and sum(x)=36.
        D = 10**6
        y = np.maximum(0, np.rint(-sol.ineqlin.marginals*D).astype(np.int64))
        residual = D*c - y @ A
        return int((y @ b + 36*max(residual)) // D)
    rules = {}
    for w in product(range(3), repeat=4):
        if min(w) != 0 or max(w) == 0 or all(j != 1 for j in w):
            continue
        rules[w] = upper(np.array(w)[G])
    print("high pair", hi0, "max single gaps",
          [rules[tuple(int(i==j) for j in range(4))] for i in range(4)],
          "max three-contact population in one gap",
          [upper(((G==i) & (np.array([int(m).bit_count() for m in M])==3)).astype(int))
           for i in range(4)], flush=True)
    tested = set()
    for start, direction in product(range(4), (1,-1)):
        p = [(start + direction*z) % 4 for z in range(4)]
        hi = tuple(sorted(p[z] for z in hi0))
        if hi in tested:
            continue
        tested.add(hi)
        gp = [p[z] if direction==1 else p[(z+1)%4] for z in range(4)]
        physical_d = [24+(z in hi) for z in range(4)]
        basic = (gaps <= [78-physical_d[i]-physical_d[(i+1)%4]
                          for i in range(4)]).all(axis=1)
        keep = basic.copy()
        for w, u in rules.items():
            keep &= (gaps[:,gp] @ np.array(w) <= u)
        old_union |= basic
        new_union |= keep
        print("  linear cuts", hi, "basic / certified gap bounds:",
              int(basic.sum()), int(keep.sum()))
print("union over high pairs:", int(old_union.sum()), "->", int(new_union.sum()))
print("excluded by largest gap:",
      sorted(Counter(map(int,gaps[old_union & ~new_union].max(axis=1))).items()))
print("first excluded placements:", placements[old_union & ~new_union][:10].tolist())
```
