```python
from itertools import permutations, combinations
from collections import Counter, defaultdict
from functools import reduce
from operator import and_
from random import Random
from pysat.solvers import Glucose4

# B vertices are 0..4; A vertices are 5..7. Orders are modulo rotation/reversal.
def cycles(neighbors):
    h, *t = sorted(neighbors)
    return [(h,) + p for p in permutations(t) if p[0] < p[-1]]

BO = [cycles(set(range(8)) - {i}) for i in range(5)]
AO = cycles(range(5))
BB = list(combinations(range(5), 2))
joins = BB + [(i, j) for i in range(5) for j in range(5, 8)]
word = (4, 1, 5, 1, 4, 1, 5)
single = [set((word[t-1], word[t])) - {1} for t in range(7)]
assert single[0] == {4, 5} and all(len(s) == 1 for s in single[1:])

# An orientation bit specifies the 4/5 singleton at the lower end of a
# B-B join; the upper end must see the opposite. Fix the first bit to zero
# by the simultaneous swap. Integer masks index the remaining 512 choices.
ALL = (1 << 512) - 1
def local_masks(i):
    nb = sorted(set(range(5)) - {i})
    buckets = defaultdict(int)
    for k in range(512):
        orientation = 2*k
        pattern = tuple(((orientation >> BB.index(tuple(sorted((i, j))))) & 1)
                        ^ int(j < i) for j in nb)
        buckets[pattern] |= 1 << k
    ans = []
    for order in BO[i]:
        allowed = 0
        for start in range(7):
            if order[start] < 5:
                continue
            p = tuple(next(iter(single[(order.index(j)-start) % 7])) - 4
                      for j in nb)
            allowed |= buckets[p] | buckets[tuple(1-b for b in p)]
        ans.append(allowed)
    return ans

masks = [local_masks(i) for i in range(5)]
rng = Random(261122254)
hist, cores = Counter(), Counter()
samples = defaultdict(list)
for _ in range(65536):
    ids = tuple(rng.randrange(360) for _ in range(5))
    ms = [masks[i][v] for i, v in enumerate(ids)]
    count = reduce(and_, ms, ALL).bit_count()
    hist[count] += 1
    if not count:
        size = next(s for s in range(3, 6)
                    if any(not reduce(and_, q, ALL) for q in combinations(ms, s)))
        cores[size] += 1
        if len(samples[size]) < 24 and ids not in samples[size]:
            samples[size].append(ids)
    elif len(samples["control"]) < 8:
        samples["control"].append(ids)
print("B sample: 65536; compatible orientations modulo swap -> frequency:",
      sorted(hist.items()), flush=True)
print("Failed B orders by smallest incompatible vertex subset:", sorted(cores.items()),
      flush=True)

def full_test(orders):
    pos = {}
    edges = []
    for i, row in enumerate(orders):
        for t, j in enumerate(row):
            pos[i,j] = (i,t)
            edges.append(((i,t), (i,(t+1) % len(row))))
    edges.extend((pos[i,j], pos[j,i]) for i,j in joins)
    inc = defaultdict(list)
    for e, (u,v) in enumerate(edges):
        inc[u].append(e)
        inc[v].append(e)
    assert len(inc) == 50 and len(edges) == 75
    assert len(set(map(frozenset, edges))) == 75 and all(len(a)==3 for a in inc.values())
    near = [(set(inc[u]) | set(inc[v])) - {e} for e,(u,v) in enumerate(edges)]
    V = lambda e,c: 1 + 6*e + c
    cnf = []
    for e, adj in enumerate(near):
        lits = [V(e,c) for c in range(6)]
        cnf.append(lits)
        cnf.extend([-a,-b] for a,b in combinations(lits,2))
        two = set().union(*(near[f] for f in adj)) - adj - {e}
        for f in adj:
            if f > e:
                cnf.extend([-V(e,c),-V(f,c)] for c in range(6))
        for f in two:
            if f > e:
                cnf.extend([-V(e,c),-V(f,c)] for c in range(2,6))
    assert len(cnf) == 3300
    with Glucose4(bootstrap_with=cnf) as solver:
        solver.conf_budget(200000)
        sat = solver.solve_limited()
        if sat is not True:
            return ("UNSAT-unverified" if sat is False else "UNKNOWN"), None
        model = {x for x in solver.get_model() if x > 0}
    colors = [next(c for c in range(6) if V(e,c) in model) for e in range(75)]
    # Independent verifier: all six endpoint sets checked in the original graph.
    for c in range(6):
        F = {frozenset(edges[e]) for e in range(75) if colors[e] == c}
        U = set().union(*F)
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {frozenset((u,v)) for u,v in edges if u in U and v in U} == F
    return "SAT-verified", ''.join(map(str, colors))

arng = Random(240218353)
for group, choices in samples.items():
    outcomes = Counter()
    for bnum, ids in enumerate(choices):
        # The all-canonical A layout and 15 other distinct A layouts per B tuple.
        for anum, n in enumerate([0] + arng.sample(range(1,12**3),15)):
            a = tuple((n // 12**i) % 12 for i in range(3))
            orders = [BO[i][v] for i,v in enumerate(ids)] + [AO[v] for v in a]
            status, cert = full_test(orders)
            outcomes[status] += 1
            if (bnum == anum == 0) or status != "SAT-verified":
                print("Group", group, "orders", [''.join(map(str,p)) for p in orders],
                      status, "colors (50 forward rim edges then 10 BB then 15 BA):",
                      cert, "sizes", [cert.count(str(c)) for c in range(6)] if cert else None,
                      flush=True)
            if status == "UNSAT-unverified":
                raise SystemExit("Unrestricted negative candidate; independent proof check needed.")
    print("Group", group, "distinct B tuples:", len(choices),
          "unrestricted outcomes:", dict(outcomes), flush=True)
```
