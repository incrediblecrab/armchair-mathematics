```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pysat.solvers import Solver

# Vertex order: x0,...,x4,y0,...,y5. Bit v denotes vertex v.
V = range(11)
X, Y = range(5), range(5, 11)
ALL, XM = (1 << 11) - 1, (1 << 5) - 1
YM = ALL ^ XM
H = [(5,0),(5,1),(6,1),(7,0),(7,2),(8,2),(9,0),(9,3),(10,3),(10,4)]
F = [(u,v) for u in (1,2,4) for v in Y]
I = [(u,v) for u in V for v in V if u != v and (u < 5) == (v < 5)]
branch = [i for i, (_,v) in enumerate(H) if v == 0]
assert len(I) == 50 and len(branch) == 3

def mask(vertices):
    return sum(1 << v for v in vertices)

def incidence(edges):
    out, inc = [0]*11, [0]*11
    for j, (u,v) in enumerate(edges):
        out[u] |= 1 << j
        inc[v] |= 1 << j
    def unions(a):
        t = [0]*(ALL+1)
        for m in range(1, ALL+1):
            b = m & -m
            t[m] = t[m ^ b] | a[b.bit_length()-1]
        return t
    return unions(out), unions(inc)

ho, hi = incidence(H)
fo, fi = incidence(F)
io, ii = incidence(I)

# For each partition retain its forward and internal crossing masks.
uncovered, private = set(), [set() for _ in H]
ncuts = 0
for sep in combinations(V, 2):
    rest = ALL ^ mask(sep)
    p = (rest-1) & rest
    while p:
        q = rest ^ p
        ncuts += 1
        h = ho[p] & hi[q]
        if h.bit_count() <= 1:
            pair = (fo[p] & fi[q], io[p] & ii[q])
            if not h:
                uncovered.add(pair)
            elif not (q & YM and p & XM & ~(1 << 4)):
                private[h.bit_length()-1].add(pair)
        p = (p-1) & rest
assert ncuts == 55*510

@cache
def lits(m):
    return tuple(i+1 for i in range(len(I)) if (m >> i) & 1)

def degree_clauses(m, low, high):
    a = lits(m)
    assert 0 <= low <= high <= len(a)
    for c in combinations(a, len(a)-low+1):
        yield list(c)
    for c in combinations(a, high+1):
        yield [-v for v in c]

def verify(rows):
    assert len(rows) == 11 and all(not (rows[v] >> v & 1) for v in V)
    dels = [mask(s) for t in range(3) for s in combinations(V,t)]
    def reach(start, deleted, adj):
        seen = todo = 1 << start
        while todo:
            b = todo & -todo
            new = adj[b.bit_length()-1] & ~(deleted | seen)
            seen |= new
            todo = (todo ^ b) | new
        return seen
    rev = [mask(u for u in V if rows[u] >> v & 1) for v in V]
    for s in dels:
        rem = ALL ^ s
        start = (rem & -rem).bit_length()-1
        assert reach(start,s,rows) == reach(start,s,rev) == rem
    assert len(dels) == 67
    assert all(rows[u].bit_count() == 3 and rev[u].bit_count() >= 4 for u in X)
    assert all(rev[v].bit_count() == 3 and rows[v].bit_count() >= 4 for v in Y)
    critical, witnesses = 0, {}
    for u in V:
        for v in V:
            if not rows[u] >> v & 1:
                continue
            minus = list(rows)
            minus[u] ^= 1 << v
            for s in dels:
                if s & ((1 << u) | (1 << v)):
                    continue
                p = reach(u,s,minus)
                if not p >> v & 1:
                    critical += 1
                    if (u,v) in H:
                        witnesses[u,v] = (p,s)
                    break
    assert sum(r.bit_count() for r in rows) == 39
    assert critical == 29 + len(witnesses)
    return critical, witnesses

joint = Counter()
infeasible = placements = 0
best, example = -1, None
for double in combinations(Y,2):
    for a,b in permutations([v for v in Y if v not in double],2):
        placements += 1
        forward = [(4,double[0]),(4,double[1]),(1,a),(2,b)]
        fm = mask(F.index(e) for e in forward)
        fixed = H + forward
        cnf, bounds = [], []
        for v in V:
            out = sum(u == v for u,_ in fixed)
            inc = sum(w == v for _,w in fixed)
            for m, used, exact in ((io[1 << v],out,v < 5),
                                   (ii[1 << v],inc,v >= 5)):
                low = (3 if exact else 4) - used
                high = low if exact else m.bit_count()
                bounds.append((m,low))
                cnf.extend(degree_clauses(m,low,high))
        for m in {m for f,m in uncovered if not f & fm}:
            cnf.append(list(lits(m)))

        # z[j] requires a private cut for H[j] in this same completion.
        z = [len(I)+1+j for j in range(len(H))]
        top = z[-1]
        aux = {}
        for j,cuts in enumerate(private):
            ws = []
            for m in {m for f,m in cuts if not f & fm}:
                if any((row & ~m).bit_count() < low for row,low in bounds):
                    continue
                if m not in aux:
                    top += 1
                    aux[m] = top
                    cnf.extend([[-top,-v] for v in lits(m)])
                ws.append(aux[m])
            cnf.append([-z[j],*ws])

        # g[r] requires at least r of the ten heavy arcs to be private.
        g = [0]
        for r in range(1,11):
            top += 1
            g.append(top)
            cnf.extend([[-top,*c] for c in combinations(z,11-r)])

        with Solver(name="g4", bootstrap_with=cnf) as sat:
            if not sat.solve():
                infeasible += 1
                continue
            branch_max = next(r for r in (3,2,1,0) if any(
                sat.solve(assumptions=[z[i] for i in c])
                for c in combinations(branch,r)))
            lo,hi_bound = 0,11
            while hi_bound-lo > 1:
                r = (lo+hi_bound)//2
                if sat.solve(assumptions=[g[r]]):
                    lo = r
                else:
                    hi_bound = r
            joint[branch_max,lo] += 1
            if lo > best:
                assert sat.solve(assumptions=[g[lo]] if lo else [])
                model = set(sat.get_model())
                rows = [0]*11
                for u,v in fixed + [e for j,e in enumerate(I,1) if j in model]:
                    rows[u] |= 1 << v
                critical,wit = verify(rows)
                assert len(wit) == lo
                best,example = lo,(forward,rows,critical,wit)

assert placements == 180 == infeasible + sum(joint.values())
print("ordered 2-deletion cuts per placement:", ncuts)
print("placements / without any strong degree-compatible completion:", placements,infeasible)
print("placements by (maximum private at x0, maximum private among all ten):", sorted(joint.items()))
print("placements admitting three at x0:", sum(n for (r,t),n in joint.items() if r == 3))
print("placements admitting all ten:", sum(n for (r,t),n in joint.items() if t == 10))
print("best heavy count:",best)
print("attaining (forward arcs, row masks, independently verified critical count, heavy arc -> (P mask,S mask)):",example)
```
