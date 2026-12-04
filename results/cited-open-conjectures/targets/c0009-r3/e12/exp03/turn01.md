```python
from itertools import combinations as C
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22
import pysat

start = monotonic()

def audit(n, blue):
    B = [[i != j and blue(min(i,j), max(i,j)) for j in range(n)] for i in range(n)]
    f = r = cycles = 0
    for i,j,k,l in C(range(n),4):
        if not (B[i][l] or B[j][k]):
            f += not B[j][l]
            r += not B[i][k]
    for s in range(n-9):
        p = [int(i == s) for i in range(n)]
        for _ in range(9):
            p = [sum(p[u] for u in range(s,t) if B[u][t]) for t in range(n)]
        cycles += sum(p[t] for t in range(s+9,n) if B[s][t])
    return f, r, cycles

assert audit(28, lambda i,j: True) == (0,0,comb(28,10))
lower = audit(27, lambda i,j: i//3 != j//3)
assert lower == (0,0,0)
print("K27 nine triples:", lower, "subsets:", comb(27,4), comb(27,10), flush=True)

def slot_red(w):
    m = len(w)
    R = [[True]*m for _ in w]
    for i in range(m):
        d = [0]*m
        d[i] = 1
        for j in range(i+1,m):
            prev = max((d[k] for k in range(i,j) if w[k] < w[j]), default=0)
            d[j] = prev+1 if prev else 0
            R[i][j] = R[j][i] = not (2 <= d[j] < 10)
    return R

def optimize(w):
    m = len(w)
    R = slot_red(w)
    def bad(a,b,c,d):
        return R[a][d] and R[b][c] and (R[b][d] or R[a][c])
    if any(bad(*q) for q in C(range(m),4)):
        return None
    # Positive occupancy in every slot. Across a red pair, four copies
    # in total make a red clique. The only other repeated-slot pattern
    # to check has multiplicities 2,1,1 in some order.
    cap = [2 if sum(R[i]) > 1 else 3 for i in range(m)]
    for i,j,k in C(range(m),3):
        for v,q in ((i,(i,i,j,k)),(j,(i,j,j,k)),(k,(i,j,k,k))):
            if bad(*q):
                cap[v] = 1
    adj = [sum(1<<j for j in range(m) if R[i][j]) for i in range(m)]
    @lru_cache(None)
    def opt(mask):
        if not mask:
            return 0,0
        bit = mask & -mask
        v = bit.bit_length()-1
        a = opt(mask ^ bit)
        val, sel = opt(mask & ~adj[v])
        return max(a, (val+cap[v]-1, sel|bit))
    gain, selected = opt(sum(1<<v for v in range(m) if cap[v]>1))
    occ = tuple(cap[v] if selected>>v & 1 else 1 for v in range(m))
    assert sum(occ) == m+gain
    assert all(sum(x for v,x in zip(w,occ) if v==rank)<=3 for rank in set(w))
    return occ

base = tuple(range(11))
words = {base}
for rank in base:
    for gap in range(12):
        words.add(base[:gap]+(rank,)+base[gap:])
rng = Random(4710)
while len(words)<2000:
    h = rng.randrange(2,12)
    sub = iter(sorted(rng.sample(range(11),h)))
    backbone = iter(base)
    positions = set(rng.sample(range(11+h),h))
    words.add(tuple(next(sub) if i in positions else next(backbone) for i in range(11+h)))

hist = Counter()
best = (0, (), ())
for w in sorted(words):
    occ = optimize(w)
    if occ is None:
        hist["mandatory red"] += 1
    else:
        hist[sum(occ)] += 1
        best = max(best, (sum(occ),w,occ))
size,w,occ = best
slots = [v for v,count in enumerate(occ) for _ in range(count)]
R = slot_red(w)
print("height-11 exact positive-allocation optima for", len(words), "words:", dict(hist))
print("best (size, ranks, occupancies):", best)
print("best audited (forward, reflected, blue):", audit(size, lambda i,j:not R[slots[i]][slots[j]]), flush=True)
if size>=28:
    print("28-vertex restriction: first 28 expanded vertices;",
          audit(28, lambda i,j:not R[slots[i]][slots[j]]), flush=True)

n = 28
edges = {q:v for v,q in enumerate(C(range(n),2),1)}
clauses = []
for i,j,k,l in C(range(n),4):
    for bridge in ((j,l),(i,k)):
        clauses.append([edges[i,l], edges[j,k], edges[bridge]])

# D[h,s,t] is forced true by an increasing blue h-edge path from s
# to t. Keep only states that have room to finish a nine-edge path.
D = {(1,s,t):v for (s,t),v in edges.items()}
nv = len(edges)
for h in range(2,10):
    for s in range(n-9):
        for t in range(s+h,n-(9-h)):
            if h<9:
                nv += 1
                D[h,s,t] = nv
                out = nv
            else:
                out = -edges[s,t]
            for u in range(s+h-1,t):
                clauses.append([-D[h-1,s,u], -edges[u,t], out])

def digest(lines):
    h = sha256()
    for line in lines:
        h.update((line+"\n").encode())
    return h.hexdigest()

print("unrestricted CNF:", n, len(edges), nv, len(clauses),
      digest(" ".join(map(str,c))+" 0" for c in clauses),
      "python-sat", pysat.__version__, flush=True)
with Glucose4(bootstrap_with=clauses, with_proof=True) as g:
    g.set_phases([v if i//3!=j//3 else -v for (i,j),v in edges.items()])
    g.conf_budget(300000)
    ans = g.solve_limited()
    print("Glucose4:", ans, g.accum_stats(), "seconds", round(monotonic()-start,2), flush=True)
    if ans is True:
        model = set(g.get_model())
        red = [q for q,v in edges.items() if v not in model]
        counts = audit(n, lambda i,j:edges[i,j] in model)
        print("K28 red edges:", red, "audit:", counts, flush=True)
        assert counts == (0,0,0)
    proof = g.get_proof() if ans is False else None

if proof is not None:
    print("proof lines/hash:", len(proof), digest(proof), flush=True)
    # Rebuild the axioms from the two traversals and a last-edge split,
    # independently of the clauses passed to Glucose.
    def e(i,j):
        i,j = sorted((i,j))
        return i*(55-i)//2+j-i
    ax = []
    for q in C(range(n),4):
        for walk in ((0,3,1,2),(3,0,2,1)):
            ax.append([e(q[a],q[b]) for a,b in zip(walk,walk[1:])])
    ids = {key:v for v,key in enumerate(
        ((h,i,j) for h in range(2,9) for i,j in C(range(n),2)
         if j-i>=h and 27-j>=9-h),379)}
    for i,u,t in C(range(n),3):
        for h in range(2,10):
            if u-i < h-1 or 27-t < 9-h:
                continue
            prefix = e(i,u) if h==2 else ids[h-1,i,u]
            target = -e(i,t) if h==9 else ids[h,i,t]
            ax.append([-prefix,-e(u,t),target])
    norm = lambda cs: sorted(tuple(sorted(c)) for c in cs)
    assert norm(ax)==norm(clauses)
    adds = deletions = 0
    empty = False
    with Minisat22(bootstrap_with=ax) as check:
        for line in proof:
            if line.startswith("d "):
                deletions += 1
                continue
            lits = list(map(int,line.split()))
            assert lits[-1]==0 and 0 not in lits[:-1]
            c = lits[:-1]
            assert not check.propagate(assumptions=[-x for x in c])[0], ("not RUP",adds,c)
            check.add_clause(c)
            adds += 1
            if not c:
                empty = True
                break
    assert empty
    print("independent RUP check: PASS; additions through empty:", adds,
          "ignored deletions:", deletions, "seconds", round(monotonic()-start,2), flush=True)
```
