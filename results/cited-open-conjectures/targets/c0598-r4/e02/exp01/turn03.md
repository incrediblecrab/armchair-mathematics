```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from pysat.solvers import Glucose4

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def paths(A):
    def go(p, left):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        nb = A[p[-1]]
        for w in bits(left & nb):
            yield from go(p+(w,), left & ~nb)
    full = (1 << len(A))-1
    for v in range(len(A)):
        yield from go((v,), full ^ (1 << v))

def attach(A,m):
    return [s | (((m>>v)&1)<<len(A)) for v,s in enumerate(A)] + [m]

cyc = [(1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6)]
M = [m for m in range(1,64) if next(paths(attach(cyc,m)),None) is None]
pair = {}
for a,b in combinations_with_replacement(M,2):
    o = tuple(e for e in (0,1) if next(paths(attach(attach(cyc,a),b|(e<<6))),None) is None)
    pair[a,b] = pair[b,a] = o

# Types 0..5 denote actual cycle vertices; outside type 6+i has mask M[i].
n = 6+len(M)
N = [s|(1<<i) for i,s in enumerate(cyc)] + [0]*len(M)
for i,m in enumerate(M,6):
    N[i] = m | (1<<i)
    for v in bits(m):
        N[v] |= 1<<i
    for j,t in enumerate(M,6):
        if 1 in pair[m,t]:
            N[i] |= 1<<j
C = list(combinations_with_replacement(range(6),3))
idx = {c:i for i,c in enumerate(C)}
Ds = [sorted({idx[tuple(sorted(d))] for d in product(*(bits(N[v]&63) for v in c))}) for c in C]

sym = []
for k,d in product(range(6),(-1,1)):
    g = [(k+d*v)%6 for v in range(6)]
    typ = g + [6+M.index(sum(1<<g[v] for v in bits(m))) for m in M]
    sym.append(([idx[tuple(sorted(g[v] for v in c))] for c in C],typ))
safe = [((1<<n)-1) & ~(N[a]|N[b]|N[c]) for a,b,c in C]
orbits = {}
for i,s in enumerate(safe):
    for r in bits(s):
        key = min((g[i],h[r]) for g,h in sym)
        orbits.setdefault(key,[]).append((i,r))

# For each robber type, ask if all necessary replies can coexist in a
# single P6-free closed neighborhood. One actual neighbor per required
# mask suffices: for cycle-only cops all vertices of that mask provide
# the same *abstract* reply. The central vertex supplies its own pass.
# This is a necessary, not sufficient, condition for real evasion.
stats = Counter()
cache = {}
def feasible(r, clauses):
    key = r,tuple(clauses)
    if key in cache:
        return cache[key]
    types = sorted(set(t for s in clauses for t in bits(s)))
    if not clauses:
        return True
    if not clauses[0]:
        return False
    assert all(t>=6 and t!=r for t in types)
    base = cyc if r<6 else attach(cyc,M[r-6])
    start = len(base)
    mask = [M[t-6] for t in types]
    allowed = {t:i+1 for i,t in enumerate(types)}
    edges,top = {},len(types)
    for a,b in combinations(range(len(types)),2):
        if len(pair[mask[a],mask[b]])==2:
            top += 1
            edges[a,b] = top
    with Glucose4() as sat:
        for s in clauses:
            sat.add_clause([allowed[t] for t in bits(s)])
        sat.set_phases([-i for i in range(1,top+1)])
        while sat.solve():
            model = set(sat.get_model())
            sel = [i for i in range(len(types)) if i+1 in model]
            A = base[:]
            for j,b in enumerate(sel):
                mb = mask[b] | ((1<<6) if r>=6 else 0)
                for k,a in enumerate(sel[:j]):
                    if pair[mask[a],mask[b]]==(1,) or edges.get((a,b),0) in model:
                        mb |= 1<<(start+k)
                A = attach(A,mb)
            bad = False
            for z,p in enumerate(paths(A)):
                bad = True
                outside = sorted(sel[v-start] for v in p if v>=start)
                cut = [-(v+1) for v in outside]
                for a,b in combinations(outside,2):
                    e = edges.get((a,b))
                    if e:
                        cut.append(-e if e in model else e)
                sat.add_clause(cut)
                stats["path cuts"] += 1
                if z>=47:
                    break
            if not bad:
                stats["SAT"] += 1
                cache[key] = True
                return True
        stats["UNSAT"] += 1
        cache[key] = False
        return False

W = safe[:]
for depth in range(40):
    print("depth",depth,"type states",sum(s.bit_count() for s in W),
          "starts with survivors",sum(map(bool,W)),
          "alternating masks",[M[t-6] for t in bits(W[idx[0,2,4]]) if t>=6],
          "local SAT stats",dict(stats),flush=True)
    U = W[:]
    for (i,r),orb in orbits.items():
        if not (W[i]>>r)&1:
            continue
        fixed = (N[r]&63) | (1<<r)
        clauses = set()
        for d in Ds[i]:
            if fixed & W[d]:
                continue
            clauses.add(N[r] & W[d] & ~fixed)
        minimal = []
        for s in sorted(clauses,key=lambda x:(x.bit_count(),x)):
            if not any((t&s)==t for t in minimal):
                minimal.append(s)
        if not feasible(r,minimal):
            for j,t in orb:
                U[j] &= ~(1<<t)
    if U==W:
        break
    W = U
print("fixed-point winning cycle placements:",[c for c,s in zip(C,W) if not s])
print("distinct orbit representatives:",len(orbits))
```
