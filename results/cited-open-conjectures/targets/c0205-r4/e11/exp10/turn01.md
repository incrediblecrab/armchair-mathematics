```python
from itertools import combinations
from collections import Counter
import random, time
import networkx as nx
from networkx.algorithms.flow import edmonds_karp
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m >> v & 1]
heavy = [(u,v) for u,v in E if base[u].bit_count() > 4
         and sum(m >> v & 1 for m in base) > 4]
vary = heavy + [(2,1),(7,9),(7,12),(6,1),(7,13),(5,3),(3,1)]
assert len(set(vary)) == len(vary) == 20 and set(vary) <= set(E)
print("sign bits, least significant first:", vary, flush=True)

# Vertex (u,s) is u+14*s. Moving the two sheet-zero tails between
# arc slots implements the head swap while keeping each head's sign.
slots = []
for e in E:
    u,v = e
    for s in range(2):
        t = 5 if (e,s)==((0,2),0) else 0 if (e,s)==((5,4),0) else u+14*s
        j = vary.index(e)+1 if e in vary else 0
        slots.append((e,s,t,v+14*s,v+14*(1-s),j))
tests = [i for i,(e,*_) in enumerate(slots) if e in heavy]
FULL = (1<<28)-1

def realize(bits):
    a = [0]*28
    realized = []
    for _,_,t,h0,h1,j in slots:
        h = h1 if j and bits >> (j-1) & 1 else h0
        assert t != h and not (a[t] >> h & 1)
        a[t] |= 1<<h
        realized.append((t,h))
    return a,realized

# Sample only to order the subsequent exhaustive constraints.
rng = random.Random(4028)
samples = [0,(1<<20)-1]+[rng.randrange(1<<20) for _ in range(30)]
cuts_seen = Counter()
hist = Counter()
for bits in samples:
    a,edges = realize(bits)
    F = nx.DiGraph()
    for w in range(28):
        F.add_edge(2*w,2*w+1,capacity=1)
    for t,h in edges:
        F.add_edge(2*t+1,2*h,capacity=1)
    ncut = 0
    for i in tests:
        t,h = edges[i]
        F.remove_edge(2*t+1,2*h)
        flow = edmonds_karp(F,2*t+1,2*h,capacity="capacity",cutoff=4).graph["flow_value"]
        F.add_edge(2*t+1,2*h,capacity=1)
        if flow < 4:
            ncut += 1
            cuts_seen[i] += 1
    hist[ncut] += 1
print("32-sample histogram (#heavy copies with endpoint cut <=3 : frequency):",
      sorted(hist.items()), flush=True)
tests.sort(key=lambda i:(cuts_seen[i], slots[i][0], slots[i][1]))

def reach(a,root,allowed):
    seen = todo = 1<<root
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = a[b.bit_length()-1] & allowed & ~seen
        todo |= fresh
        seen |= fresh
    return seen

def connectivity(a):
    rev = [0]*28
    for t,m in enumerate(a):
        while m:
            b = m & -m
            rev[b.bit_length()-1] |= 1<<t
            m ^= b
    ncheck = 0
    for d in range(4):
        for S in combinations(range(28),d):
            keep = FULL ^ sum(1<<x for x in S)
            w = (keep & -keep).bit_length()-1
            ncheck += 1
            X = reach(a,w,keep)
            if X != keep:
                return ncheck,(X,S,keep^X)
            Y = reach(rev,w,keep)
            if Y != keep:
                return ncheck,(keep^Y,S,Y)
    assert ncheck == 3683
    return ncheck,None

pool = IDPool(start_from=21)
solver = Solver(name="cadical195")
def add_endpoint_test(i):
    L = [pool.id() for _ in range(28)]
    S = [pool.id() for _ in range(28)]
    solver.append_formula(CardEnc.atmost(S,3,vpool=pool,encoding=EncType.seqcounter).clauses)
    solver.append_formula([[-x,-z] for x,z in zip(L,S)])
    solver.add_clause([L[slots[i][2]]])
    for q,(_,_,t,h0,h1,j) in enumerate(slots):
        # The guard literal is false exactly when this head is active.
        for h,guard in ([(h0,[j]),(h1,[-j])] if j else [(h0,[])]):
            if i == q:
                solver.add_clause(guard+[-L[h]])
                solver.add_clause(guard+[-S[h]])
            else:
                solver.add_clause(guard+[-L[t],L[h],S[h]])
    return L,S

def solve_bounded(n):
    solver.conf_budget(n)
    return solver.solve_limited()

start = time.monotonic()
witness_vars = {}
result = True
for pos,i in enumerate(tests,1):
    witness_vars[i] = add_endpoint_test(i)
    result = solve_bounded(15000 if pos < len(tests) else 60000)
    print("prefix",pos,"added",slots[i][:2],"SAT?",result,
          "cumulative conflicts",solver.accum_stats()["conflicts"],
          "seconds",round(time.monotonic()-start,2),flush=True)
    if result is False:
        print("EXCLUDED all 1048576 bounded assignments: no common assignment for prefix",
              [slots[x][:2] for x in tests[:pos]],flush=True)
        break
    if time.monotonic()-start > 150 and pos < len(tests):
        for x in tests[pos:]:
            witness_vars[x] = add_endpoint_test(x)
        result = solve_bounded(50000)
        break

separated = 0
while len(witness_vars) == len(tests) and result is True:
    model = set(solver.get_model())
    bits = sum(1<<j for j in range(20) if j+1 in model)
    a,edges = realize(bits)
    witnesses = []
    for i in tests:
        t,h = edges[i]
        L,S = witness_vars[i]
        cut = [v for v in range(28) if S[v] in model]
        keep = FULL ^ sum(1<<v for v in cut)
        b = a.copy()
        b[t] ^= 1<<h
        assert len(cut)<=3 and t not in cut and h not in cut and not (reach(b,t,keep)>>h & 1)
        witnesses.append((t,h,cut))
    ncheck,fail = connectivity(a)
    if fail is None:
        degrees = [(m.bit_count(),sum(row >> v & 1 for row in a)) for v,m in enumerate(a)]
        assert all(min(p)>=4 and p!=(4,4) for p in degrees)
        assert set((t,h) for t,h,_ in witnesses) == {
            (t,h) for t,h in edges if degrees[t][0]>4 and degrees[h][1]>4}
        print("CANDIDATE bits",bits,"switch ((0,2),0) with ((5,4),0)",
              "adjacency masks",a,"heavy cuts",witnesses,"connectivity passes",ncheck,
              "degree histogram",Counter(degrees),flush=True)
        break
    X,S,Y = fail
    clause = set()
    for _,_,t,h0,h1,j in slots:
        if X>>t & 1:
            if Y>>h0 & 1:
                assert j
                clause.add(-j)
            if j and Y>>h1 & 1:
                clause.add(j)
    assert not (clause & model)
    solver.add_clause(list(clause))
    separated += 1
    if time.monotonic()-start>215:
        print("time guard after",separated,"nonconnectivity clauses",flush=True)
        result = None
        break
    result = solve_bounded(50000)
if len(witness_vars)==len(tests) and result is False:
    print("EXCLUDED all 1048576 bounded assignments; connectivity clauses",separated)
elif result is None:
    print("UNKNOWN for last solve; no exclusion inferred from a budget limit")
solver.delete()
```
