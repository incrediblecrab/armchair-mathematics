```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver
import numpy as np

start = monotonic()
C, A, B = tuple(range(6)), tuple(range(6, 17)), tuple(range(17, 32))
J, K = C + A, C + B
cycle = ["a1", "b2", "a3", "b1", "a2", "b3"]
extra = [x+y for x, y in combinations("ab12345", 2) if x+y not in cycle]
label = dict(zip(K, cycle + extra))
base = [0]*32

def edge(g, i, j):
    g[i] |= 1 << j
    g[j] |= 1 << i

for i in C:
    edge(base, i, (i+1) % 6)
for i, m in zip(A, (42,82,100,73,896,1590,1307,1197,9298,5220,3145)):
    assert m < 1 << i
    for j in range(i):
        if m >> j & 1:
            edge(base, i, j)
for i, j in combinations(K, 2):
    disjoint = set(label[i]).isdisjoint(label[j])
    if i in C and j in C:
        assert bool(base[i] >> j & 1) == disjoint
    elif disjoint:
        edge(base, i, j)

def var(i, j):
    i, j = sorted((i, j))
    assert i in A and j in B
    return 1 + 15*(i-6) + j-17

forced = var(6, K[(cycle+extra).index("ab")])
print("KG labels 17..31:", extra, "forced variable:", forced, flush=True)

# Tabulate the five-vertex graph and sixth-vertex neighborhood of each labeled P6.
pairs5 = tuple(combinations(range(5), 2))
template = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    e = {tuple(sorted(t)) for t in zip(p, p[1:])}
    key = sum(1 << h for h, ij in enumerate(pairs5) if ij in e)
    template[key].add(sum(1 << i for i in range(5) if (i, 5) in e))
assert sum(map(len, template.values())) == 360

# Exact clauses for all mixed six-sets with a singleton exclusive side.
cuts = set()
for seed, opposite in ((J, B), (K, A)):
    for s in combinations(seed, 5):
        common = sum(1 << h for h, i in enumerate(s) if i in C)
        if common == 31:
            continue
        key = sum(((base[s[i]] >> s[j]) & 1) << h for h, (i,j) in enumerate(pairs5))
        nbs = template.get(key, ())
        if not nbs:
            continue
        for x in opposite:
            known = sum(((base[x] >> i) & 1) << h for h, i in enumerate(s) if i in C)
            for m in nbs:
                if m & common == known:
                    cuts.add(tuple(sorted(
                        -var(i,x) if m >> h & 1 else var(i,x)
                        for h,i in enumerate(s) if i not in C
                    )))
print("distinct singleton-side P6 clauses by length:",
      sorted(Counter(map(len,cuts)).items()), flush=True)
solver = Solver(name="g4", bootstrap_with=sorted(cuts))
nextvar = 165
def fresh():
    global nextvar
    nextvar += 1
    return nextvar

guards = {forced: "force 6-ab"}
witness_cache = {}
for name, seed, opposite in (("II",J,B), ("KG",K,A)):
    totals = Counter()
    seedmask = sum(1 << i for i in seed)
    for t in combinations(seed, 3):
        covered = 0
        for i in t:
            covered |= base[i] | (1 << i)
        if covered & seedmask != seedmask:
            continue
        totals["dominating"] += 1
        witnesses = []
        automatic = False
        for x in opposite:
            if covered >> x & 1:
                continue
            absent = tuple(sorted(var(x,i) for i in t if i not in C))
            if not absent:
                automatic = True
                break
            if len(absent) == 1:
                witnesses.append(-absent[0])
            else:
                if absent not in witness_cache:
                    q = witness_cache[absent] = fresh()
                    for z in absent:
                        solver.add_clause([-q,-z])
                witnesses.append(witness_cache[absent])
        if not automatic:
            g = fresh()
            guards[g] = (name, t)
            solver.add_clause([-g] + witnesses)
            totals["guarded"] += 1
    print(name, dict(totals), flush=True)

def sat(assumptions, deadline):
    while monotonic() < deadline:
        solver.conf_budget(8000)
        res = solver.solve_limited(assumptions=list(assumptions))
        if res is not None:
            return res
    return None

def mixed_violations(adj):
    # Grow induced paths; "available" excludes the prefix and all neighbors
    # of nonterminal prefix vertices.
    out = set()
    def grow(p, available):
        if len(p) == 6:
            if p[0] < p[-1]:
                left = [v for v in p if v in A]
                right = [v for v in p if v in B]
                assert left and right, ("induced P6 inside seed", p)
                out.add(tuple(sorted(
                    -var(i,j) if adj[i] >> j & 1 else var(i,j)
                    for i in left for j in right
                )))
            return
        last = p[-1]
        cand = adj[last] & available
        rest = available & ~adj[last]
        while cand:
            b = cand & -cand
            cand ^= b
            grow(p+(b.bit_length()-1,), rest)
    for v in range(32):
        grow((v,), ((1 << 32)-1) ^ (1 << v))
    return out

def independent_census(adj):
    hits = count = 0
    for s in combinations(range(32), 6):
        count += 1
        m = sum(1 << i for i in s)
        deg = sorted((adj[i] & m).bit_count() for i in s)
        if deg != [1,1,2,2,2,2]:
            continue
        seen = frontier = 1 << s[0]
        while frontier:
            b = frontier & -frontier
            frontier ^= b
            new = adj[b.bit_length()-1] & m & ~seen
            frontier |= new
            seen |= new
        hits += seen == m
    assert count == 906192
    return count, hits

def W3(adj):
    closed = [adj[i] | (1 << i) for i in range(32)]
    n = np.asarray(closed, dtype=np.uint32)
    w = ~(n[:,None,None] | n[None,:,None] | n[None,None,:])
    index = tuple(np.array(list(combinations_with_replacement(range(32),3))).T)
    nb = [[j for j in range(32) if m >> j & 1] for m in closed]
    lookup = np.zeros((4,256), dtype=np.uint32)
    for h in range(4):
        for v in range(1,256):
            b = v & -v
            lookup[h,v] = int(lookup[h,v ^ b]) | closed[8*h+b.bit_length()-1]
    while True:
        rows = w[index]
        print("W3 nonempty rows / states / pincer mask:", np.count_nonzero(rows),
              sum(int(x).bit_count() for x in rows), int(w[0,2,4]), flush=True)
        replies = np.zeros_like(w)
        for h in range(4):
            replies |= lookup[h,(w >> (8*h)) & 255]
        for axis in range(3):
            old = np.moveaxis(replies,axis,0)
            new = np.empty_like(old)
            for i in range(32):
                new[i] = np.bitwise_and.reduce(old[nb[i]],axis=0)
            replies = np.moveaxis(new,0,axis)
        nxt = w & replies
        if np.array_equal(nxt,w):
            print("robber wins against three:", bool(np.all(rows != 0)), flush=True)
            return
        w = nxt

steps = 0
while True:
    res = sat(guards, start+225)
    if res is None:
        print("INCONCLUSIVE: time budget; separation rounds:",steps,"clauses:",len(cuts))
        break
    if not res:
        core = list(solver.get_core() or [])
        initial = len(core)
        for q in core.copy():
            if q not in core or monotonic() > start+265:
                continue
            sub = [v for v in core if v != q]
            if sat(sub,start+270) is False:
                core = list(solver.get_core() or [])
        print("UNSAT; separation rounds:",steps,"P6 clauses:",len(cuts),
              "initial/reduced core sizes:",initial,len(core))
        print("sufficient conditions:",[guards[q] for q in core])
        break
    model = set(solver.get_model())
    adj = base.copy()
    for i in A:
        for j in B:
            if var(i,j) in model:
                edge(adj,i,j)
    violations = mixed_violations(adj)
    if violations:
        assert violations.isdisjoint(cuts)
        for clause in sorted(violations):
            solver.add_clause(clause)
        cuts.update(violations)
        steps += 1
        if steps <= 4 or steps % 20 == 0:
            print("separation round",steps,"added",len(violations),flush=True)
        continue
    print("MILESTONE; separation rounds:",steps,"cross masks for rows 6..16, bit j-17:",
          [(adj[i] >> 17) for i in A], flush=True)
    six, hits = independent_census(adj)
    print("independent census:",hits,"induced P6 /",six,flush=True)
    assert not hits
    dom = [t for t in combinations(range(32),3)
           if (adj[t[0]] | adj[t[1]] | adj[t[2]] | sum(1 << i for i in t)) == 2**32-1]
    assert all(not set(t).issubset(J) and not set(t).issubset(K) for t in dom)
    print("mixed dominating triples:",len(dom),"first:",dom[:1],flush=True)
    W3(adj)
    break
solver.delete()
```
