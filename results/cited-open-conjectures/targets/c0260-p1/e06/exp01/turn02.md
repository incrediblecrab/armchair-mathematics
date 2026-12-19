```python
from itertools import permutations, product, combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Exhaust all rotation systems of the simple six-pentagon quotient K6.
# Every resulting graph has cyclic edge-connectivity >= 5:
# rounding a split pentagon to its majority side removes >= 2 rim-cut
# edges and changes <= 2 join endpoints. A cut of size <= 4 therefore
# rounds to a cut of K6 of size <= 4, with one empty shore. Before
# rounding that shore had <= 4 vertices (at most two split pentagons).
# It is acyclic: any non-rim cycle needs >= 3 joins and >= 3 rim edges
# since K6 has neither loops nor parallel edges.
def canon(p):
    p = tuple(p)
    return min(a[i:]+a[:i] for a in (p,p[::-1]) for i in range(5))

Q = range(6)
orders = [sorted({canon(p) for p in permutations(set(Q)-{b})}) for b in Q]
index = [{p:i for i,p in enumerate(L)} for L in orders]
actions = [[] for _ in range(6*12)]
for perm in permutations(Q):
    root = perm.index(0)
    maps = [[index[perm[b]][canon(perm[v] for v in p)] for p in orders[b]]
            for b in Q]
    inv = [perm.index(b) for b in Q]
    actions[12*root+maps[root].index(0)].append((inv, maps))
assert all(len(a)==10 for a in actions)

def reps():
    seen = set()
    for tail in product(range(12), repeat=5):
        if tail in seen:
            continue
        t = (0,)+tail
        orbit = {tuple(maps[b][t[b]] for b in inv[1:])
                 for r in Q for inv,maps in actions[12*r+t[r]]}
        assert tail in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        yield t, 12*len(orbit)
    assert len(seen)==12**5

def edge(u,v):
    return min(u,v), max(u,v)

R = [edge(5*b+i,5*b+(i+1)%5) for b in Q for i in range(5)]
def matching(t):
    return tuple(sorted(edge(5*b+orders[b][t[b]].index(d),
                             5*d+orders[d][t[d]].index(b))
                        for b,d in combinations(Q,2)))

def conflicts(E):
    inc = [set() for _ in range(30)]
    for i,(u,v) in enumerate(E):
        inc[u].add(i)
        inc[v].add(i)
    line = [(inc[u]|inc[v])-{i} for i,(u,v) in enumerate(E)]
    near = [(i,j) for i in range(45) for j in sorted(line[i]) if j<i]
    far = [(i,j) for i in range(45)
           for j in sorted(set.union(*(line[k] for k in line[i]))-line[i]) if j<i]
    return near, far

@lru_cache(None)
def onehot(p):
    return [[1+i*p+c for c in range(p)] for i in range(45)] + [
        [-1-i*p-a,-1-i*p-b] for i in range(45) for a,b in combinations(range(p),2)]

def formula(p,ordinary,near,far):
    return onehot(p) + [[-1-i*p-c,-1-j*p-c] for i,j in near for c in range(p)] + [
        [-1-i*p-c,-1-j*p-c] for i,j in far for c in range(ordinary,p)]

def verify(E,C,ordinary,p):
    assert len(C)==len(E)==len(set(E)) and set(C)<=set(range(p))
    for c in range(p):
        F = {e for e,a in zip(E,C) if a==c}
        U = {v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=ordinary:
            assert {e for e in E if e[0] in U and e[1] in U}==F

def solve(E,cnf,p,ordinary):
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if not s.solve():
            return None
        pos = set(v for v in s.get_model() if v>0)
    C = [next(c for c in range(p) if 1+i*p+c in pos) for i in range(45)]
    verify(E,C,ordinary,p)
    return C

def profile(M,C):
    mc = [-1]*30
    strong = [0]*30
    for (u,v),c in zip(R+list(M),C):
        if c>=2:
            strong[u] |= 1<<c
            strong[v] |= 1<<c
    for (u,v),c in zip(M,C[30:]):
        mc[u]=mc[v]=c
    mask = sum(1<<(30*u+v) for u,v in combinations(range(30),2)
               if u//5!=v//5 and mc[u]==mc[v]
               and not (strong[u]&strong[v]&~(1<<mc[u])))
    return mask,mc,C[:30]

# This extra diagnostic measures the proposed pressure, not unrestricted
# colorability: can exactly one rim edge per pentagon be strong?
onebreak = [[1+6*i,2+6*i,271+i] for i in range(30)] + [
    [-271-5*b-i,-271-5*b-j] for b in Q for i,j in combinations(range(5),2)]

def read_profile(profs,bits,E,M):
    for mask,mc,rc in profs:
        if not bits & ~mask:
            C = rc+[mc[u] for u,v in M]
            verify(E,C,2,6)
            return C
    return None

start = monotonic()
stats, populations, examples = Counter(), Counter(), set()
profiles, break_profiles = [], []
complete = True
for t,w in reps():
    M = matching(t)
    E = R+list(M)
    bits = sum(1<<(30*u+v) for u,v in M)
    near,far = conflicts(E)
    six = None
    C = read_profile(profiles,bits,E,M)
    if C is None:
        six = formula(6,2,near,far)
        C = solve(E,six,6,2)
        if C is None:
            print("APPARENT UNRESTRICTED FAILURE; requires proof",t,E,flush=True)
            raise SystemExit
        profiles.append(profile(M,C))
        stats['unrestricted_SAT']+=1
    else:
        stats['unrestricted_profile']+=1

    cls = 'I' if solve(E,formula(3,3,near,far),3,3) is not None else 'II'
    B = C if sum(c>=2 for c in C[:30])==6 else read_profile(break_profiles,bits,E,M)
    if B is None:
        B = solve(E,(six if six is not None else formula(6,2,near,far))+onebreak,6,2)
        if B is not None:
            break_profiles.append(profile(M,B))
    elif B is C:
        break_profiles.append(profile(M,B))
    result = (cls,'one-break' if B is not None else 'needs-extra-breaks')
    if B is not None:
        assert all(sum(c>=2 for c in B[5*b:5*b+5])==1 for b in Q)
    populations[result,'orbits']+=1
    populations[result,'rotations']+=w
    stats['orbits']+=1
    stats['rotations']+=w
    if result not in examples:
        print("first",result,"orders",[orders[b][t[b]] for b in Q],
              "M",M,"rim_then_sorted_matching",
              ''.join(map(str,B if B is not None else C)),flush=True)
        examples.add(result)
    if monotonic()-start>265:
        complete=False
        break
print("complete",complete,"stats",dict(stats),"populations",dict(populations),flush=True)
if complete:
    assert stats['rotations']==12**6
```
