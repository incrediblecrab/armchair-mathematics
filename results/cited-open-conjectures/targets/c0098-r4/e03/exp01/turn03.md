```python
from itertools import combinations
from functools import cache
from collections import Counter

p = 19
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
rays = ((1, 0), (0, 1), (1, 1))
internal = {0, 1, 19}

@cache
def fibers(weights):
    out = []
    for levels in combinations(range(1, p), len(weights)):
        def fill(i, left, row):
            if not left:
                out.append(row)
                return
            for w in set(left):
                j = left.index(w)
                fill(i+1, left[:j]+left[j+1:], row+((levels[i], w),))
        fill(0, weights, ())
    return tuple(out)

@cache
def scale(F, a):
    return tuple(sorted(((a*c % p, m) for c, m in F)))

@cache
def first_reps(weights):
    return sorted({min(scale(F, a) for a in range(1, p)) for F in fibers(weights)})

def canonical(F, G, H):
    # The equal-profile pair occupies e1,e2. The unique-profile ray is e1+e2.
    # Its stabilizer preserving the pair consists of scalars and scalar*swap.
    return min((min(scale(F,a),scale(G,a)), max(scale(F,a),scale(G,a)), scale(H,a))
               for a in range(1, p))

bits = {}
for i, j in combinations(range(3), 2):
    x,y = rays[i]
    u,v = rays[j]
    for c in range(1,p):
        for d in range(1,p):
            dx,dy = (d*u-c*x)%p,(d*v-c*y)%p
            w = dy*inv[dx]%p if dx else 19
            bits[i,j,c,d] = 0 if w in internal else 1<<w

def extend(cost, i, j, F, G):
    # Three nested bitsets: exterior rays with L(w) >= 1,2,3.
    a,b,c = cost
    for z,m in F:
        for t,n in G:
            bit = bits[i,j,z,t]
            a |= bit
            if m+n >= 3:
                b |= bit
            if m+n == 4:
                c |= bit
    return a,b,c

def total(cost):
    return sum(map(int.bit_count, cost))

# Independently compute the exact local obstruction from the axial triple.
# Normalize a chosen double level to 1 and one of its heights to 0 by a shear.
# Its other height d forces all four allowed slopes, since k=4.
local = Counter()
for t in range(2,p):
    A = (0,1,t)
    for d in range(1,p):
        K = {(b-a)%p for b in (0,d) for a in A}
        if len(K) > 4:
            continue
        assert len(K) == 4
        double_levels = []
        for c in range(1,p):
            allowed = [b for b in range(p)
                       if all((b-a)*inv[c]%p in K for a in A)]
            if len(allowed) >= 2:
                double_levels.append(c)
        local[t,tuple(double_levels)] += 1
print("Normalized local cases (axis parameter, possible double levels): multiplicity",
      sorted(local.items()), flush=True)
max_double = max(len(levels) for t,levels in local)

for pair, third in [((2,2,2),(2,1,1)), ((2,2,2),(2,2)), ((2,2,1),(2,2,2))]:
    survivors = set()
    tested_pairs = kept_pairs = raw = 0
    for F in first_reps(pair):
        for G in fibers(pair):
            tested_pairs += 1
            base = extend((0,0,0), 0,1,F,G)
            if total(base) > 6:
                continue
            kept_pairs += 1
            for H in fibers(third):
                cost = extend(base, 0,2,F,H)
                if total(cost) > 6:
                    continue
                cost = extend(cost, 1,2,G,H)
                if total(cost) <= 6:
                    raw += 1
                    survivors.add(canonical(F,G,H))
    print("r,s",(3,3),"profiles",(pair,pair,third),
          "normalized first pairs",tested_pairs,"within exterior budget",kept_pairs,
          "completions before final symmetry reduction",raw,
          "weighted GL(2,19) orbits",len(survivors),flush=True)
    by_budget = Counter()
    lift_possible = 0
    for F,G,H in survivors:
        cost = extend(extend(extend((0,0,0),0,1,F,G),0,2,F,H),1,2,G,H)
        by_budget[1+3*4+total(cost)] += 1
        if all(sum(m==2 for c,m in row) <= max_double for row in (F,G,H)):
            lift_possible += 1
    print("1+sum L distribution",sorted(by_budget.items()),
          "orbits surviving axial triple / double-level test",lift_possible,flush=True)
```
