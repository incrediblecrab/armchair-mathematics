```python
from itertools import permutations, product
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

q, T, L = 9, 36, 68
V = tuple(range(16))
bits = [tuple((i >> b) & 1 for b in (3, 2, 1, 0)) for i in V]
plant = {0: 3, 7: 6, 11: 6, 13: 6, 14: 6}
sub = [tuple(i for i in range(4) if mask >> i & 1) for mask in range(1, 15)]
hh = sorted(product(range(5), repeat=4),
            key=lambda h: (sum((x-2)**2 for x in h), h))

@lru_cache(maxsize=50000)
def margins(a, b, caps):
    a, b = 9*a, 9*b
    lo = max(0, a+b-T, a-caps[2], b-caps[1])
    hi = min(a, b, caps[3], caps[0]+a+b-T)
    return [(T-a-b+z, b-z, a-z, z) for z in range(lo, hi+1)]

def make_flow(M, R, C):
    cap = [[0]*10 for _ in range(10)]
    for i in range(4):
        cap[8][i], cap[4+i][9] = R[i], C[i]
        for j in range(4):
            cap[i][4+j] = M[4*i+j]
    flow = 0
    while flow < T:
        parent = [-1]*10
        parent[8] = 8
        queue = [8]
        for i in queue:
            for j,v in enumerate(cap[i]):
                if v and parent[j] == -1:
                    parent[j] = i
                    queue.append(j)
            if parent[9] != -1:
                break
        assert parent[9] != -1
        j, d = 9, T
        while j != 8:
            i = parent[j]
            d = min(d, cap[i][j])
            j = i
        j = 9
        while j != 8:
            i = parent[j]
            cap[i][j] -= d
            cap[j][i] += d
            j = i
        flow += d
    return tuple(cap[4+j][i] for i in range(4) for j in range(4))

def target(M):
    rowcap = tuple(sum(M[4*i:4*i+4]) for i in range(4))
    colcap = tuple(sum(M[j::4]) for j in range(4))
    MI = [tuple(sum(M[4*i+j] for i in I) for j in range(4)) for I in sub]
    rr, cc = {}, {}
    for a,b,c,d in hh:
        if (a,b) not in rr:
            rr[a,b] = [(r, tuple(sum(r[i] for i in I) for I in sub))
                       for r in margins(a,b,rowcap)]
        if not rr[a,b]:
            continue
        if (c,d) not in cc:
            cc[c,d] = [(s, tuple(sum(map(min,s,m)) for m in MI))
                       for s in margins(c,d,colcap)]
        for s,bound in cc[c,d]:
            for r,demand in rr[a,b]:
                if all(x<=y for x,y in zip(demand,bound)):
                    X = make_flow(M,r,s)
                    assert sum(X)==T and all(0<=x<=m for x,m in zip(X,M))
                    assert all(sum(x*b[j] for x,b in zip(X,bits))%9==0
                               for j in range(4))
                    return X
    return None

def experiment(fixed, seconds):
    free = tuple(i for i in V if i not in fixed)
    literal = lambda i,t: 8*free.index(i)+t
    nv = 8*len(free)
    cnf = CardEnc.atleast(lits=list(range(1,nv+1)), bound=L-sum(fixed.values()),
                          top_id=nv, encoding=EncType.cardnetwrk)
    for i in free:
        for t in range(2,9):
            cnf.append([-literal(i,t), literal(i,t-1)])
    actions = []
    for p in permutations(range(4)):
        perm = [sum(bits[i][p[j]] << (3-j) for j in range(4)) for i in V]
        for flip in ([0] if fixed else V):
            actions.append(tuple(perm[i]^flip for i in free))
    name = 'planted' if fixed else 'unrestricted'
    start = monotonic()
    tested = 0
    clauses = set()
    with Solver(name='g4', bootstrap_with=cnf.clauses) as solver:
        while monotonic()-start < seconds:
            # Limit each SAT call as well as the entire experiment.
            solver.conf_budget(2000)
            sat = solver.solve_limited()
            if sat is False:
                print(name,'EXHAUSTED',tested,'models,',len(clauses),
                      'distinct witness clauses',flush=True)
                return
            if sat is None:
                continue
            model = set(solver.get_model())
            M = [fixed.get(i,0) for i in V]
            for i in free:
                M[i] = sum(literal(i,t) in model for t in range(1,9))
            excess = sum(M)-L
            assert excess>=0
            for i in sorted(free,key=lambda i:(M[i],i)):
                d = min(M[i],excess)
                M[i] -= d
                excess -= d
            assert sum(M)==L
            X = target(M)
            if X is None:
                print(name,'CANDIDATE',M,'no feasible cuts among 625 h',flush=True)
                return
            tested += 1
            added = 0
            for g in actions:
                clause = tuple(-literal(i,X[j]) for i,j in zip(free,g) if X[j])
                if clause not in clauses:
                    solver.add_clause(clause)
                    clauses.add(clause)
                    added += 1
            assert added
            if tested in (1,100,1000):
                print(name,'progress',tested,len(clauses),'last M,X',M,X,flush=True)
        print(name,'INCOMPLETE',tested,'models,',len(clauses),
              'distinct witness clauses',flush=True)

experiment(plant,115)
experiment({},140)
```
