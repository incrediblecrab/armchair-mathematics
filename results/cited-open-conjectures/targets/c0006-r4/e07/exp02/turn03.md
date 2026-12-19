```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from hashlib import sha256
from time import monotonic
import math
import random

from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Generate, solve, and check in one run; no files from earlier turns are needed.
start = monotonic()
N = 30
V = range(N)
pairs = list(combinations(V, 2))
pool = IDPool()
B = {p: pool.id(("blue", *p)) for p in pairs}
decode = {x: p for p, x in B.items()}
def edge(i, j):
    return B[min(i, j), max(i, j)]

base = []
def or_gate(x, a, b):
    base.extend([[-a, x], [-b, x], [-x, a, b]])

pre, suf = {}, {}
for j in range(1, N):
    for i in range(j):
        if i == 0:
            pre[i,j] = B[i,j]
        else:
            pre[i,j] = pool.id(("pre",i,j))
            or_gate(pre[i,j], pre[i-1,j], B[i,j])
    for i in reversed(range(j)):
        if i == j-1:
            suf[i,j] = B[i,j]
        else:
            suf[i,j] = pool.id(("suf",i,j))
            or_gate(suf[i,j], suf[i+1,j], B[i,j])

q = {p: pool.id(("cut", *p)) for p in pairs}
for i,j in pairs:
    x = B[i,j]
    if j+1 < N:
        base.append([-q[i,j+1], q[i,j]])
    if i > 0:
        base.append([-x, -pre[i-1,j], q[i,j]])
    if i+1 < j and j+1 < N:
        base.append([-x, -suf[i+1,j], -q[i,j+1]])
    if 0 < i < j-1:
        base.append([-pre[i-1,j], -suf[i+1,j], -q[i,j], x]
                    + ([q[i,j+1]] if j+1 < N else []))

for i in V:
    base.extend(CardEnc.atleast([edge(i,j) for j in V if i != j], bound=5,
                vpool=pool, encoding=EncType.seqcounter).clauses)

paths, P = [], {}
for h in range(1,5):
    for i in V:
        for d in range(h, N-8+h+1):
            j = (i+d) % N
            if h == 1:
                P[h,i,d] = -edge(i,j)
            else:
                y = P[h,i,d] = pool.id(("path",h,i,d))
                for u in range(h-1,d):
                    paths.append([-P[h-1,i,u], edge((i+u)%N,j), y])
for i,j in pairs:
    if 4 <= j-i <= N-4:
        paths.append([-P[4,i,j-i], -P[4,j,N-j+i]])

# Independently reconstruct transitions by choosing the three vertices, rather
# than extending entries of the path table. Complementary arcs are disjoint.
expected = Counter()
for a in V:
    for b in V:
        for c in V:
            u, d = (b-a)%N, (c-a)%N
            if 0 < u < d:
                for h in (2,3,4):
                    if h-1 <= u and d <= N-8+h:
                        expected[tuple(sorted((-P[h-1,a,u],edge(b,c),P[h,a,d])))] += 1
for a,b in pairs:
    if min((b-a)%N, (a-b)%N) >= 4:
        expected[tuple(sorted((-P[4,a,(b-a)%N],-P[4,b,(a-b)%N])))] += 1
assert expected == Counter(tuple(sorted(c)) for c in paths)

# Check canonical cuts against literal AP5 traversal on every six-vertex graph.
pp = list(combinations(range(6),2))
quints = list(combinations(range(6),5))
valid = 0
for mask in range(1 << len(pp)):
    blue = {p for k,p in enumerate(pp) if mask >> k & 1}
    avoid = not any({(a,e),(b,e),(b,d),(c,d)} <= blue for a,b,c,d,e in quints)
    cols = [[i for i in range(j) if (i,j) in blue] for j in range(6)]
    L = [min(s,default=6) for s in cols]
    U = [max(s,default=-1) for s in cols]
    t = [max([i]+[j for j in range(i+1,6) if (i,j) in blue and L[j]<i])
         for i in range(6)]
    filled = {(i,j) for i,j in pp if L[j]<=i<=U[j] and
              (j==t[i] or (j<t[i] and i==U[j]) or (j>t[i] and i==L[j]))}
    assert (filled == blue) == avoid
    valid += avoid
print("cut audit: 32768 graphs,",valid,"AP5-free; path audit:",len(paths),"clauses",flush=True)

def cycle(vs):
    return [edge(vs[t-1],vs[t]) for t in range(8)]

def separate(blue, seed):
    rng = random.Random(seed)
    R = [[i!=j and edge(i,j) not in blue for j in V] for i in V]
    @lru_cache(None)
    def ways(a,i,left):
        if not left:
            return int(R[i][a])
        return sum(ways(a,j,left-1) for j in range(i+1,N-left+1) if R[i][j])
    roots = [ways(a,a,7) for a in V]
    def unrank(z):
        for a,w in enumerate(roots):
            if z<w: break
            z -= w
        vs = [a]
        for left in range(7,0,-1):
            for j in range(vs[-1]+1,N-left+1):
                if not R[vs[-1]][j]: continue
                w = ways(a,j,left-1)
                if z<w:
                    vs.append(j)
                    break
                z -= w
            else:
                raise AssertionError("cycle unranking failed")
        return vs
    n = sum(roots)
    return n, [cycle(unrank(z)) for z in rng.sample(range(n), min(120,n))]

def direct(blue):
    mask = sum(1<<p for p,ij in enumerate(pairs) if B[ij] not in blue)
    red = sum(all(B[u,v] not in blue for u,v in zip(s,s[1:]))
              and B[s[0],s[-1]] not in blue for s in combinations(V,8))
    ap = sum(all(x in blue for x in (B[a,e],B[b,e],B[b,d],B[c,d]))
             for a,b,c,d,e in combinations(V,5))
    print("red mask lex/LSB",hex(mask),"MC8",red,"of",math.comb(N,8),
          "AP5",ap,"of",math.comb(N,5),flush=True)
    assert (red,ap) == (0,0)

def timed(s,secs):
    timer = Timer(secs,s.interrupt)
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

band = {B[i,j] for i,j in pairs if j-i<=3}
n_band, cuts = separate(band,0)
phases = [x if x in band else -x for x in B.values()]
assert n_band == 9
with Glucose4(bootstrap_with=base+cuts) as s:
    for it in range(8):
        s.set_phases(phases)
        if timed(s,4) is not True:
            break
        blue = set(s.get_model()) & decode.keys()
        n,new = separate(blue,it+1)
        if n == 0:
            direct(blue)
            raise SystemExit
        cuts.extend(new)
        for c in new:
            s.add_clause(c)

for c in cuts:
    edges = [decode[x] for x in c]
    vs = sorted({i for e in edges for i in e})
    assert len(edges) == len(vs) == 8
    assert set(edges) == set(zip(vs,vs[1:])) | {(vs[0],vs[-1])}

print("unrestricted search:",pool.top,"variables,",len(base),"+",len(paths),
      "base/path clauses,",len(cuts),"decoded cycle lemmas",flush=True)
with Glucose4(bootstrap_with=base+cuts+paths,with_proof=True) as s:
    s.set_phases(phases)
    ans = timed(s,150)
    print("solver status",ans,"conflicts",s.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-start,1),flush=True)
    if ans is True:
        direct(set(s.get_model()) & decode.keys())
        raise SystemExit
    if ans is None:
        raise SystemExit("unrestricted search timed out; no certificate")
    proof = s.get_proof()

# The checker starts WITHOUT the dynamically separated clauses. Check those
# by RUP too. It only propagates, never searches. Ignoring deletions is sound.
F = base+paths
def line(c):
    return (" ".join(map(str,[*c,0]))+"\n").encode()
fh = sha256(f"p cnf {pool.top} {len(F)}\n".encode())
for c in F:
    fh.update(line(c))
ph = sha256()
checked = Counter()
root_conflict = False
with Minisat22(bootstrap_with=F) as checker:
    def add(c,kind):
        global root_conflict
        if not root_conflict:
            consistent,_ = checker.propagate(assumptions=[-x for x in c])
            if consistent:
                raise AssertionError(("not RUP",kind,dict(checked),c))
            root_conflict = not checker.add_clause(c,no_return=False)
        checked[kind] += 1
        ph.update(line(c))

    for c in cuts:
        add(c,"cycle lemmas")
    empty = False
    for raw in proof:
        tok = raw.split()
        if not tok:
            continue
        if tok[0] == "d":
            checked["ignored deletions"] += 1
            continue
        xs = list(map(int,tok))
        assert xs[-1] == 0 and 0 not in xs[:-1]
        add(xs[:-1],"solver additions")
        if len(xs)==1:
            empty = True
            break
    if not empty:
        add([],"final empty")
    assert root_conflict

print("VERIFIED RUP THROUGH EMPTY CLAUSE:",dict(checked),flush=True)
print("unrestricted deterministic CNF sha256",fh.hexdigest())
print("addition-only RUP trace sha256",ph.hexdigest())
print("R_ord(MC8,AP5) <= 30; upward counterexample at (8,5) excluded.")
```
