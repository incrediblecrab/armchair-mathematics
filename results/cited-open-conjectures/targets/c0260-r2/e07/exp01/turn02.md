```python
from itertools import combinations
from collections import Counter
import hashlib, random, time
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
def edge(u, v):
    return (u, v) if u < v else (v, u)

cycles = [(0,5,7,4,11,14,9,10), (1,2,37,38,43,40,42,3,6),
          (8,13,15,12,17,22,24,21,16), (18,19,20,25,23),
          (26,31,29,32,27,28,33,30,35,36,41,39,34)]
F = sorted(edge(v, c[i-1]) for c in cycles for i, v in enumerate(c))
M = [(0,1),(2,7),(3,5),(4,6),(8,9),(10,15),(11,13),(12,14),
     (16,20),(17,18),(19,28),(21,23),(22,25),(24,29),(26,27),
     (30,32),(31,33),(34,38),(35,40),(36,37),(39,42),(41,43)]
B = M[:7] + [(19,28)]
fixed = sorted(set(M)-set(B))
V = sorted(v for e in B for v in e)
P = sorted(set(combinations(V, 2)) - set(F))
idx = {e:i for i,e in enumerate(P)}
rng = random.Random(584)
inc = [[] for _ in range(44)]
for i,(u,v) in enumerate(F):
    inc[u].append(i)
    inc[v].append(i)
assert all(len(a)==2 for a in inc)
base_adj = [set() for _ in range(44)]
for u,v in F+fixed:
    base_adj[u].add(v)
    base_adj[v].add(u)
stack, seen = [0], {0}
while stack:
    a = stack.pop()
    for b in base_adj[a]-seen:
        seen.add(b)
        stack.append(b)
assert len(seen)==44

# Enumerate the legal eight-pair replacements just once.
N = 946509
U = np.empty((N,8), dtype=np.uint8)
pmask = [0]*16
pid = {}
for k,(u,v) in enumerate(P):
    i,j = V.index(u),V.index(v)
    pmask[i] |= 1<<j
    pid[i,j] = k
row, n = [0]*8, 0
def enum(mask, depth):
    global n
    if not mask:
        U[n] = row
        n += 1
        return
    b = mask & -mask
    i = b.bit_length()-1
    rest = mask ^ b
    opt = rest & pmask[i]
    while opt:
        a = opt & -opt
        opt ^= a
        row[depth] = pid[i,a.bit_length()-1]
        enum(rest^a, depth+1)
enum(65535,0)
assert n==N

# Each vertex has two F-edge slots and a matching half-edge slot.
# A selected pair equates its two half-edge colors. Across every edge,
# the other slots at its two ends must have disjoint strong colors.
def x(slot,c):
    return 1+6*slot+c
clauses = []
for slot in range(88):
    xs = [x(slot,c) for c in range(6)]
    clauses.append(xs)
    clauses.extend([-a,-b] for a,b in combinations(xs,2))
for v in range(44):
    for a,b in combinations(inc[v]+[44+v],2):
        clauses.extend([-x(a,c),-x(b,c)] for c in range(6))
for i,(u,v) in enumerate(F):
    for a in [s for s in inc[u] if s!=i]+[44+u]:
        for b in [s for s in inc[v] if s!=i]+[44+v]:
            clauses.extend([-x(a,c),-x(b,c)] for c in range(2,6))
def join(u,v,guard):
    for c in range(6):
        a,b = x(44+u,c),x(44+v,c)
        clauses.extend([guard+[-a,b],guard+[a,-b]])
    for a in inc[u]:
        for b in inc[v]:
            clauses.extend(guard+[-x(a,c),-x(b,c)] for c in range(2,6))
for u,v in fixed:
    join(u,v,[])
sel = [529+i for i in range(len(P))]
for k,(u,v) in enumerate(P):
    join(u,v,[-sel[k]])
single = {v:sel[-1]+1+i for i,v in enumerate(V)}
for v in V:
    a,b = inc[v]
    clauses.append([-single[v], x(a,1), x(b,1)])
solver = Solver(name="g4", bootstrap_with=clauses)

def from_model(m):
    pos = set(z for z in solver.get_model() if z>0)
    colors = [next(c for c in range(6) if x(i,c) in pos) for i in range(88)]
    assert all(colors[44+u]==colors[44+v] for u,v in m)
    return dict(list(zip(F,colors[:44]))+[(e,colors[44+e[0]]) for e in m])

def verify_and_relation(m,col):
    es = F+m
    assert len(set(es))==66 and sorted(v for e in m for v in e)==list(range(44))
    assert set(col)==set(es) and all(0<=c<6 for c in col.values())
    for c in range(6):
        group = [e for e in es if col[e]==c]
        ends = {v for e in group for v in e}
        assert len(ends)==2*len(group)
        if c>=2:
            assert sum(u in ends and v in ends for u,v in es)==len(group)
    p = {v:col[e] for e in m for v in e}
    A = {v:{col[F[i]] for i in inc[v] if col[F[i]]>=2} for v in V}
    rel = np.array([p[u]==p[v] and A[u].isdisjoint(A[v]) for u,v in P],dtype=bool)
    assert all(rel[idx[e]] for e in set(m)-set(fixed))
    return rel

def word(col):
    return ''.join(str(col[e]) for e in sorted(col))
def decode(m,w):
    return dict(zip(sorted(F+m),map(int,w),strict=True))

history = hashlib.sha256()
best = (0,None)
counts = Counter()
def apply(m,col,mode):
    global U,best
    mask = verify_and_relation(m,col)
    covered = mask[U].all(axis=1)
    gain = int(covered.sum())
    counts[mode] += 1
    if gain:
        r = tuple(sorted(set(m)-set(fixed)))
        w = word(col)
        history.update(repr((r,w,gain)).encode()+b'\n')
        if gain>best[0]:
            best = (gain,(mode,r,w,int(mask.sum())))
        U = U[~covered]
    return gain

r1 = [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(13,19),(15,28)]
for m,w in [(M,"423013110321002150413102101040310242131003150412103101002410321010"),
            (fixed+r1,"354210143023100431201031012104031042131003150412103101002410321010")]:
    apply(m,decode(m,w),"previous")
assert len(U)==N-150
rounds = 0
max_free_zero = [x(44+v,0) for v in V]
while len(U) and time.monotonic()-start<225:
    pick = list(map(int,U[rng.randrange(len(U))]))
    ass = [sel[k] for k in pick]
    m = fixed+[P[k] for k in pick]
    if not solver.solve(assumptions=ass):
        print("PENDING unrestricted UNSAT, F =", F, "M' =", sorted(m),flush=True)
        break
    col = from_model(m)
    assert apply(m,col,"unrestricted")>=1
    # Seek a second witness for this SAME graph, with potentially much
    # broader reuse. Failure of any preference is not a coloring failure.
    if len(U) and solver.solve(assumptions=ass+max_free_zero):
        wide = from_model(m)
        prefs = list(single.values())
        rng.shuffle(prefs)
        while prefs and not solver.solve(assumptions=ass+max_free_zero+prefs):
            core = set(solver.get_core())
            drop = next(t for t in prefs if t in core)
            prefs.remove(drop)
        if prefs:
            wide = from_model(m)
        apply(m,wide,"zero:"+str(len(prefs)))
    rounds += 1
    if rounds in (1,10,50,100,250,500,1000,2500,5000):
        print("round / covered / remaining:",rounds,N-len(U),len(U),flush=True)
solver.delete()
print("FINAL: rounds, covered, remaining:",rounds,N-len(U),len(U))
print("witness types:",sorted(counts.items()))
print("largest newly covered batch (count; type, free matching, lex color word, compatible pairs):",best)
print("positive-gain transcript SHA256:",history.hexdigest())
if len(U):
    print("first remaining matching:", [P[int(k)] for k in U[0]])
```
