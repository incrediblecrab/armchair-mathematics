```python
from itertools import combinations
from collections import defaultdict
from pysat.solvers import Minisat22

seed = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
n = len(seed)
V = range(n)
F = (1 << n) - 1
B = [1 << i for i in V]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(rows):
    return [sum(B[i] for i in V if rows[i] & B[j]) for j in V]

heavy = [(i,j) for i in V for j in bits(seed[i])
         if seed[i].bit_count() > 3 and transpose(seed)[j].bit_count() > 3]
assert len(heavy) == 11
matchings = [m for s in range(1, n+1) for m in combinations(heavy, s)
             if len({i for i,j in m}) == len({j for i,j in m}) == s]
matchings.sort(key=lambda m: ((7,0) not in m, len(m), m))
assert matchings[0] == ((7,0),)

def witnesses(H):
    N = [0] * (1 << n)
    tight = []
    for x in range(1, 1 << n):
        b = x & -x
        N[x] = N[x ^ b] | H[b.bit_length()-1]
        s = x.bit_count()
        if s <= n-3:
            delta = N[x].bit_count() - s
            if delta < 3:
                return None
            if delta == 3:
                tight.append(x)
    w = {(i,j): [] for i in V for j in bits(H[i])}
    for x in tight:
        for i in bits(x):
            private = H[i] & ~N[x ^ B[i]]
            for j in bits(private):
                # Forbidden columns for p(x): everything outside N(x), plus j.
                w[i,j].append((x, (F ^ N[x]) | B[j]))
    return w

def has_permutation(dom):
    owner = [-1] * n
    def augment(i, seen):
        for j in bits(dom[i]):
            if j in seen:
                continue
            seen.add(j)
            if owner[j] < 0 or augment(owner[j], seen):
                owner[j] = i
                return True
        return False
    return all(augment(i, set()) for i in sorted(V, key=lambda i: dom[i].bit_count()))

def pv(i,j):
    return 1 + n*i + j

def solve(w, forced, bad, degree_feasible):
    clauses = []
    for group in ([[pv(i,j) for j in V] for i in V] +
                  [[pv(i,j) for i in V] for j in V]):
        clauses.append(group)
        clauses.extend([-a,-b] for a,b in combinations(group,2))
    clauses.extend([pv(i,j)] for i,j in forced)
    selectors = {}
    for (i,j), options in w.items():
        clause = [pv(i,j)]  # Pair the entry, or exhibit a sole crossing.
        for x,z in options:
            key = (x,z)
            if key not in selectors:
                a = n*n + 1 + len(selectors)
                selectors[key] = a
                clauses.extend([-a,-pv(u,v)] for u in bits(x) for v in bits(z))
            clause.append(selectors[key])
        clauses.append(clause)
    with Minisat22(bootstrap_with=clauses) as sat:
        if degree_feasible and sat.solve(assumptions=[-pv(i,j) for i,j in bad]):
            model = set(sat.get_model())
            return True, tuple(next(j for j in V if pv(i,j) in model) for i in V)
        return sat.solve(), None

deletions = [sum(B[i] for i in t) for s in range(3) for t in combinations(V,s)]
assert len(deletions) == 106

def reach(rows, start, live):
    seen = front = B[start]
    while front:
        adj = 0
        for i in bits(front):
            adj |= rows[i]
        front = adj & live & ~seen
        seen |= front
    return seen

def certify(H,p):
    D = [sum(B[v] for v in V if v != i and H[i] & B[p[v]]) for i in V]
    rev = transpose(D)
    degrees = [(D[i].bit_count(),rev[i].bit_count()) for i in V]
    assert (3,3) not in degrees
    for s in deletions:
        live = F ^ s
        start = next(bits(live))
        assert reach(D,start,live) == reach(rev,start,live) == live
    cuts = {}
    for i in V:
        for j in bits(D[i]):
            reduced = D.copy()
            reduced[i] ^= B[j]
            for s in deletions:
                if s & (B[i] | B[j]):
                    continue
                x = reach(reduced,i,F ^ s)
                if x & B[j]:
                    continue
                y = F ^ (x | s)
                assert [(u,v) for u in bits(x) for v in bits(D[u] & y)] == [(i,j)]
                cuts[i,j] = (x,s)
                break
            else:
                raise AssertionError(("removable",i,j))
    return D,degrees,cuts

stats = defaultdict(lambda: [0]*6)
hits = 0
for m in matchings:
    keys = ["all", "size="+str(len(m))]
    if (7,0) in m:
        keys.append("contains 7->0")
    def count(stage):
        for key in keys:
            stats[key][stage] += 1
    count(0)
    H = [seed[i] | B[i] for i in V]
    for i,j in m:
        H[i] ^= B[j]
    w = witnesses(H)
    if w is None:
        continue
    count(1)
    forced = [(i,j) for (i,j),options in w.items() if not options]
    consistent = len({i for i,j in forced}) == len({j for i,j in forced}) == len(forced)
    if m == ((7,0),):
        print("7->0 alone: expansion passed; forced entries", forced, "consistent", consistent)
    if not consistent:
        continue
    count(2)
    C = transpose(H)
    bad = [(i,j) for i,j in w if H[i].bit_count() == C[j].bit_count() == 4]
    dom = [F]*n  # Nonentries are legal pairs too.
    for i,j in forced:
        dom[i] = B[j]
    for i,j in bad:
        dom[i] &= ~B[j]
    degree_feasible = has_permutation(dom)
    if degree_feasible:
        count(3)
    minimal,p = solve(w, forced, bad, degree_feasible)
    if minimal:
        count(4)
    if p is not None:
        count(5)
        hits += 1
        D,degrees,cuts = certify(H,p)
        print("CERTIFIED", "thinning",m,"p",p,"row masks",D,"(out,in)",degrees,
              "strong deletion checks",len(deletions),"arc:(U,S)",cuts,flush=True)

print("heavy entries",heavy)
print("columns: matchings | expansion | consistent forced pairs | forced + no-(3,3) permutation | simultaneous witnesses (degrees unrestricted) | simultaneous witnesses + no-(3,3)")
for key in sorted(stats):
    print(key, *stats[key], sep=" | ")
print("certified hits",hits)
```
