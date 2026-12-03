```python
from itertools import combinations
from collections import Counter
from random import Random
from pysat.solvers import Solver

rng = Random(14979)
k = 3

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(A):
    B = [0] * len(A)
    for u, row in enumerate(A):
        for v in bits(row):
            B[v] |= 1 << u
    return B

def reach(A, start, live):
    seen = todo = start & live
    while todo:
        b = todo & -todo
        todo ^= b
        add = A[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def fan(A, ports):
    # For U nonempty, delete N+(U) and disable the exit arcs at U's ports.
    # A tight cut becomes deficient precisely upon losing a unique arc
    # to one of its external neighbors. Reverse all arcs for the entry test.
    n = len(A)
    full = (1 << n) - 1
    union = [0] * (1 << n)
    repeated = [0] * (1 << n)
    critical = set()
    for U in range(1, full + 1):
        b = U & -U
        rest = U ^ b
        row = A[b.bit_length()-1]
        union[U] = union[rest] | row
        repeated[U] = repeated[rest] | (union[rest] & row)
        N = union[U] & ~U
        cap = N.bit_count() + (U & ports).bit_count()
        if cap < k:
            return False, set()
        if cap == k:
            unique = N & ~repeated[U]
            if unique:
                for u in bits(U):
                    critical.update((u,v) for v in bits(A[u] & unique))
    return True, critical

def linkage(A, I, O):
    n = len(A)
    full = (1 << n) - 1
    for j in range(k):
        for T in combinations(range(n), j):
            live = full ^ mask(T)
            if not (reach(A, I, live) & O):
                return False
    return True

def evaluate(A, I, O):
    B = transpose(A)
    di = [x.bit_count() + ((I >> v) & 1) for v,x in enumerate(B)]
    do = [x.bit_count() + ((O >> v) & 1) for v,x in enumerate(A)]
    joint = sum(x == y == k for x,y in zip(di,do))
    if min(di + do) < k or joint:
        return "degree", None
    good, c = fan(A, O)
    if not good:
        return "exit", None
    good, d = fan(B, I)
    if not good:
        return "entry", None
    assert linkage(A, I, O)
    crit = c | {(v,u) for u,v in d}
    heavy = {(u,v) for u,row in enumerate(A) for v in bits(row)
             if do[u] > k and di[v] > k}
    redundant = sorted(heavy - crit)
    # After an arc deletion, passing the exit fan already implies linkage:
    # after <=2 vertex deletions a surviving entry can still reach an exit.
    return "pass", (redundant, len(heavy), list(zip(di,do)))

def ring(A, I, O, copies):
    n = len(A)
    D = [row << (i*n) for i in range(copies) for row in A]
    for i in range(copies):
        for u,v in zip(bits(O), bits(I)):
            D[i*n+u] |= 1 << (((i+1) % copies)*n+v)
    return D

def direct(A, I, O, copies):
    n = len(A)
    D = ring(A,I,O,copies)
    B = transpose(D)
    N = len(D)
    full = (1 << N) - 1
    cuts = [(T, full ^ mask(T)) for j in range(k)
            for T in combinations(range(N),j)]
    for T,live in cuts:
        root = live & -live
        if reach(D,root,live) != live or reach(B,root,live) != live:
            return {"intact_failure": T}
    # One representative per arc orbit under chamber rotation.
    bad, witnesses = [], []
    for u,row in enumerate(D[:n]):
        for v in bits(row):
            D[u] ^= 1 << v
            for T,live in cuts:
                if ((live >> u) & (live >> v) & 1
                    and not (reach(D,1 << u,live) >> v) & 1):
                    witnesses.append((u,v,T))
                    break
            else:
                bad.append((u,v))
            D[u] ^= 1 << v
    out = {"intact_cuts_passed": len(cuts), "redundant_per_cell": bad}
    if not bad:
        out["all_arc_orbit_separators"] = witnesses
    return out

stats, hist, best, examples = {}, {}, {}, {}
def submit(tag,A,I,O):
    st, data = evaluate(A,I,O)
    stats.setdefault(tag,Counter())[st] += 1
    if st != "pass":
        return
    red, h, deg = data
    hist.setdefault(tag,Counter())[len(red)] += 1
    key = (len(red), len(A), h)
    if tag not in best or key < best[tag]:
        best[tag] = key
        examples[tag] = (A[:],I,O,red,deg)

# Balanced heavy-path cells: R_i has (in,out)=(3,4), C_i has (4,3).
# Inside a cell the R-to-C arcs are precisely the alternating path
# R0-C0-R1-C1-...-R(m-1)-C(m-1) in the heavy bipartite graph.
def path_cells(m, I, O, count):
    n = 2*m
    E = [(u,v) for u in range(n) for v in range(n) if u != v]
    L = {e:i+1 for i,e in enumerate(E)}
    heavy = {(i,m+i) for i in range(m)} | {(i+1,m+i) for i in range(m-1)}
    clauses = []
    for u in range(m):
        for v in range(m,n):
            x = L[u,v]
            clauses.append([x if (u,v) in heavy else -x])
    def exact(X,t):
        for J in combinations(X,t+1):
            clauses.append([-x for x in J])
        for J in combinations(X,len(X)-t+1):
            clauses.append(list(J))
    for u in range(n):
        exact([L[u,v] for v in range(n) if v != u],
              3 + int(u < m) - ((O >> u) & 1))
        exact([L[v,u] for v in range(n) if v != u],
              3 + int(u >= m) - ((I >> u) & 1))
    with Solver(name='g3', bootstrap_with=clauses) as s:
        for _ in range(count):
            s.set_phases([i if rng.randrange(2) else -i for i in L.values()])
            if not s.solve():
                return
            model = s.get_model()[:len(E)]
            A = [0]*n
            for val in model:
                if val > 0:
                    u,v = E[val-1]
                    A[u] |= 1 << v
            yield A
            s.add_clause([-x for x in model])

for m in (3,4,5,6):
    for a in range(4):
        for b in range(4):
            for rep in range(2):
                gates = lambda t: mask(rng.sample(range(m),t) +
                                       rng.sample(range(m,2*m),3-t))
                I,O = gates(a),gates(b)
                for A in path_cells(m,I,O,4):
                    submit("heavy-path",A,I,O)

# Three superposed layers. Each starts with an entry-to-exit path;
# remaining vertices are inserted as directed ears x->v->y.
# Different layers use disjoint arcs and distinct entry/exit ports.
def ears(n):
    A = [0]*n
    entries = rng.sample(range(n),3)
    exits = rng.sample(range(n),3)
    if any(u == v for u,v in zip(entries,exits)):
        return
    for first,last in zip(entries,exits):
        perm = [v for v in range(n) if v not in (first,last)]
        rng.shuffle(perm)
        t = rng.randrange(0, min(4,len(perm))+1)
        path = [first] + perm[:t] + [last]
        if any((A[u]>>v)&1 for u,v in zip(path,path[1:])):
            return
        for u,v in zip(path,path[1:]):
            A[u] |= 1 << v
        B = transpose(A)
        for v in perm[t:]:
            starts = [u for u in path if not (A[u]>>v)&1]
            ends = [w for w in path if not (A[v]>>w)&1]
            if not starts or not ends:
                return
            u = min(starts,key=lambda x:(A[x].bit_count()+B[x].bit_count(),
                                         rng.random()))
            w = min(ends,key=lambda x:(A[x].bit_count()+B[x].bit_count()
                                       +int(x==u),rng.random()))
            A[u] |= 1<<v
            A[v] |= 1<<w
            B[v] |= 1<<u
            B[w] |= 1<<v
            path.append(v)
    return A,mask(entries),mask(exits)

for n in (7,8,9,10):
    for _ in range(2000):
        obj = ears(n)
        if obj:
            submit("superposed-ear",*obj)

# Two other chamber generators, passed through the same degree filter.
for n in (5,6,7,8,9):
    for _ in range(100):
        I,O = mask(rng.sample(range(n),3)),mask(rng.sample(range(n),3))
        A = [0]*n
        for u in range(n):
            for d in (-1,1,2):
                A[u] |= 1 << ((u+d)%n)
        for u in rng.sample(range(n),rng.randrange(n+1)):
            choices = [v for v in range(n) if u != v and not (A[u]>>v)&1]
            A[u] |= 1 << rng.choice(choices)
        submit("chorded-cycle",A,I,O)
        A = [0]*n
        for rev,roots in ((False,I),(True,O)):
            for root in bits(roots):
                order = [root] + rng.sample([v for v in range(n) if v!=root],n-1)
                for j in range(1,n):
                    w = order[j]
                    candidates = []
                    for z in order[:j]:
                        u,v = (w,z) if rev else (z,w)
                        if not (A[u]>>v)&1:
                            candidates.append((u,v))
                    u,v = rng.choice(candidates) if candidates else (
                        (w,root) if rev else (root,w))
                    A[u] |= 1 << v
        submit("rooted-splice",A,I,O)

for tag in stats:
    print(tag,"filters",dict(stats[tag]),"redundancy histogram",
          sorted(hist.get(tag,{}).items()),flush=True)
    if tag in examples:
        A,I,O,red,deg = examples[tag]
        print("best: rows as bitmasks",A,"entries",list(bits(I)),
              "exits",list(bits(O)),"(in,out)",deg,
              "redundant internal heavy arcs",red)
        for copies in (2,3):
            print("direct",copies,direct(A,I,O,copies),flush=True)
```
