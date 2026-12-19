```python
from itertools import combinations, permutations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = range(20)
pairs = list(combinations(V, 2))
patterns = [(0,) + p for p in permutations(range(1, 5)) if p[0] < p[-1]]
cycles = [{tuple(sorted((p[i-1], p[i]))) for i in range(5)} for p in patterns]
pool = IDPool()
E = {p: pool.id() for p in pairs}
def e(a, b): return E[min(a, b), max(a, b)]
F = [[-e(a,b), -e(b,c), -e(a,c)] for a,b,c in combinations(V,3)]
for v in V:
    F.extend(CardEnc.atmost([e(v,w) for w in V if w != v], 8, vpool=pool,
                            encoding=EncType.seqcounter).clauses)

def neg(x): return not x if type(x) is bool else -x
def clause(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])

# z <=> skip OR (red edge AND tail).
def step(skip, blue, tail):
    z = pool.id()
    clause(neg(skip), z)
    clause(blue, neg(tail), z)
    clause(-z, skip, -blue)
    clause(-z, skip, tail)
    return z

@lru_cache(None)
def inner(h,i,j,k):
    if j-i+1 < k: return False
    if k == 1: return True
    skip = inner(h, i+h, j-1+h, k)
    tail = inner(1-h, i+1-h, j-h, k-1)
    return step(skip, e(i,j), tail)

@lru_cache(None)
def outer(h,i,j,t):
    if t == 0: return True
    a,b = (19-j,i) if h == 0 else (i,19-j)
    if a < (t+1)//2 or b < t//2: return False
    u,v = (i,j+1) if h == 0 else (i-1,j)
    return step(outer(h,u,v,t), e(u,v), outer(1-h,u,v,t-1))

for i,j in pairs:
    for h in (0,1):
        clause(neg(inner(h,i,j,9)))
        for k in range(2,min(8,j-i+1)+1):
            clause(neg(inner(h,i,j,k)), neg(outer(h,i,j,9-k)))
            clause(neg(inner(h,i,j,k)), inner(h,i,j,k-1))

zig = (0,8,1,7,2,6,3,5,4)
for s in combinations(V,9):
    if s[-1]-s[0] <= 11:
        for t in (s,s[::-1]):
            F.append([e(t[a],t[b]) for a,b in zip(zig,zig[1:])])

# If a blue pair is wholly outside the current path on the required
# side, at least one of its endpoints is a red extension. Take pairs
# outside-in in the ordering, but extend the path from the inside out.
R = {1:1, 2:3, 3:5, 4:7, 5:10, 6:12, 7:15, 8:17}
before = len(F)
for k,m in R.items():
    t = 9-k
    sizes = {((t+1)//2, (t+1)//2)}
    if k <= 2:  # Both starting orientations exist on the very same seed.
        sizes = {(t//2,(t+1)//2), ((t+1)//2,t//2)}
    for l,r in sizes:
        if 2*(l+r)+m > 20: continue
        for seq in combinations(V,2*(l+r)):
            if seq[2*l]-seq[2*l-1]-1 >= m:
                F.append([-e(a,b) for a,b in zip(seq[::2],seq[1::2])])
print("outer blue-pair obstruction clauses:",len(F)-before,flush=True)

# Every m-subset in [i,j] has a red P_k. Forbid selecting m vertices
# on which no eligible low or high endpoint has the requisite inner flag.
# This uses Table 8 only at smaller, exact parameters.
for k,m in R.items():
    if k < 3: continue
    for i in range(21-m):
        for j in range(i+m-1,20):
            prev = [True]+[False]*m
            for v in range(i,j+1):
                cur = prev.copy()
                for r in range(max(1,m-(j-v)),min(m,v-i+1)+1):
                    tests = [prev[r-1]]
                    if r <= m-k+1: tests.append(neg(inner(0,v,j,k)))
                    if r >= k: tests.append(neg(inner(1,i,v,k)))
                    if any(x is False for x in tests): continue
                    tests = [x for x in tests if x is not True]
                    if r == m:
                        clause(*(neg(x) for x in tests))
                    elif prev[r] is False and len(tests) <= 1:
                        cur[r] = tests[0] if tests else True
                    elif prev[r] is not True:
                        z = pool.id()
                        clause(neg(prev[r]),z)
                        clause(*(neg(x) for x in tests),z)
                        cur[r] = z
                prev = cur

for j in range(1,20):
    w = []
    for v in range(1,20):
        if v != j:
            z = pool.id()
            F.extend([[-z,e(0,v)],[-z,e(j,v)]])
            w.append(z)
    F.append([e(0,j)]+w)

X = {r:{v:pool.id() for v in range(r,r+16)} for r in range(1,5)}
for r,row in X.items():
    F.append(list(row.values()))
    F.extend([[-x,-y] for x,y in combinations(row.values(),2)])
    if r > 1:
        F.extend([[-x,-y] for a,x in X[r-1].items() for b,y in row.items() if a>=b])
print("common formula:",pool.top,len(F),flush=True)

def case_formula(c):
    A = F.copy()
    # Disjoint cases: c is the least pattern present through 0. A later
    # case can be certified first without assuming earlier cases UNSAT.
    for q in range(c):
        for tail in combinations(range(1,20),4):
            t = (0,)+tail
            A.append([-e(t[a],t[b]) for a,b in sorted(cycles[q])])
    for r,s in combinations(range(5),2):
        sign = 1 if (r,s) in cycles[c] else -1
        for a in (X[r] if r else [0]):
            for b in X[s]:
                if a < b:
                    A.append(([-X[r][a]] if r else [])+[-X[s][b],sign*e(a,b)])
    return A

def check(A,proof):
    # Guard the entire database so even a level-zero unit conflict
    # is tested by an explicit propagation with an assumption.
    g = pool.top+1
    n = 0
    digest = sha256()
    with Solver(name='m22',bootstrap_with=([-g]+c for c in A)) as Q:
        for line in proof:
            digest.update((line+'\n').encode())
            if line.startswith('d'): continue
            c = list(map(int,line.split()))
            assert c.pop() == 0 and 0 not in c
            assert not Q.propagate(assumptions=[g]+[-x for x in c])[0], (n,c)
            n += 1
            Q.add_clause([-g]+c)
            if not c: break
        assert not Q.propagate(assumptions=[g])[0]
    return n,digest.hexdigest()

def recount(pos):
    B = {p for p in pairs if E[p] in pos}
    hits = [0,0]
    cnt = 0
    for s in combinations(V,9):
        cnt += 1
        for h,t in enumerate((list(s),list(reversed(s)))):
            p = []
            while t:
                p.append(t.pop(0))
                if t: p.append(t.pop())
            hits[h] += all(tuple(sorted((u,v))) not in B for u,v in zip(p,p[1:]))
    triples = list(combinations(V,3))
    tri = sum((a,b) in B and (a,c) in B and (b,c) in B for a,b,c in triples)
    print("BLUE",sorted(B),"nine-subsets/triples/direct/reflected/triangles",
          cnt,len(triples),*hits,tri,flush=True)
    assert (cnt,len(triples),*hits,tri) == (167960,1140,0,0,0)

start = monotonic()
for c in (11,10,9,8,7,6,5,4,3,2,1,0):
    left = 255-(monotonic()-start)
    if left < 6: break
    A = case_formula(c)
    with Solver(name='g4',bootstrap_with=A,with_proof=True) as S:
        alarm = Timer(min(left,22 if c else 65),S.interrupt)
        alarm.daemon = True
        alarm.start()
        try: ans = S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print("least pattern",c,patterns[c],"clauses",len(A),"status",ans,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        if ans is True:
            recount(set(S.get_model()))
            break
        if ans is False:
            print("verified RUP additions and SHA-256:",check(A,S.get_proof()),flush=True)
```
