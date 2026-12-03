```python
from itertools import combinations, permutations, product
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Test whether v and *all its first neighbors* can be bad when delta = 5.
# A=N1(v), B contains N2(v) (pad to delta-1), C is a common external pool.
# Only A has its badness tested. Retain delta outgoing arcs at each b in B
# and replace its k external targets by the first k members of C. For every
# a in A the external union can only shrink: its new size is the old maximum
# of the individual sizes, at most the old union size. This also handles b->v.
D = 5
A = range(D)
B = range(D, 2*D-1)
K = range(2*D-1)
C = range(len(K), len(K)+D)
W = range(len(K)+D)

def representatives():
    pairs = list(combinations(A, 2))
    perms = list(permutations(A))
    seen, reps = set(), []
    for choices in product(range(3), repeat=len(pairs)):
        row = [0]*D
        for (i,j), t in zip(pairs, choices):
            if t == 1: row[i] |= 1 << j
            if t == 2: row[j] |= 1 << i
        row = tuple(row)
        if min(row) == 0 or row in seen:
            continue
        reps.append(row)
        arcs = [(i,j) for i in A for j in A if row[i] >> j & 1]
        for p in perms:
            permrow = [0]*D
            for i,j in arcs:
                permrow[p[i]] |= 1 << p[j]
            seen.add(tuple(permrow))
    return sorted(reps, key=lambda row: -sum(x.bit_count() for x in row)), len(seen)

def neg(x):
    return not x if type(x) is bool else -x

def test(row, budget):
    pool, cnf = IDPool(), []
    def clause(*xs):
        if not any(x is True for x in xs):
            cnf.append([x for x in xs if x is not False])
    def atmost(xs, k):
        k -= sum(x is True for x in xs)
        xs = [x for x in xs if type(x) is not bool]
        if k < 0:
            cnf.append([])
        elif k < len(xs):
            cnf.extend(CardEnc.atmost(xs, bound=k, vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    E = {}
    for i in K:
        for j in W:
            if i == j or (i in A and j in C):
                E[i,j] = False
            elif i in A and j in A:
                E[i,j] = bool(row[i] >> j & 1)
            else:
                E[i,j] = pool.id()
    for i,j in combinations(K, 2):
        clause(neg(E[i,j]), neg(E[j,i]))
    for i in K:
        dest = list(K if i in A else W)
        atmost([neg(E[i,j]) for j in dest], len(dest)-D)
        if i in B:
            atmost([E[i,j] for j in dest], D)
            for s,t in zip(C,list(C)[1:]):
                clause(neg(E[i,t]), E[i,s])
    # Relabel B to sort its incoming-from-A column vectors lexicographically.
    for b,c in zip(B,list(B)[1:]):
        prefix = True
        for i in A:
            x,y = E[i,b],E[i,c]
            clause(neg(prefix), x, neg(y))
            q = pool.id()
            clause(neg(prefix), neg(x), neg(y), q)
            clause(neg(prefix), x, y, q)
            prefix = q
    for a in A:
        second = []
        for j in W:
            if a == j or E[a,j] is True:
                continue
            s = pool.id()
            second.append(s)
            for i in K:
                clause(neg(E[a,i]), neg(E[i,j]), E[a,j], s)
        atmost(second + [neg(E[a,i]) for i in K], len(K)-1)
    with Glucose4(bootstrap_with=cnf) as solver:
        solver.conf_budget(budget)
        ans = solver.solve_limited()
        if ans is not True:
            return ans, None
        pos = set(x for x in solver.get_model() if x > 0)
    N = [{j for j in W if E[i,j] is True or
          (type(E[i,j]) is int and E[i,j] in pos)} for i in K]
    assert all(len(n) >= D for n in N)
    assert all(i not in N[i] for i in K)
    assert not any(j in N[i] and i in N[j] for i,j in combinations(K,2))
    S = [(set().union(*(N[i] for i in N[a])) - N[a]) - {a} for a in A]
    assert all(len(S[a]) < len(N[a]) for a in A)
    return True, (list(map(sorted,N)),list(map(sorted,S)))

start = monotonic()
reps, labeled = representatives()
print("A types:",len(reps),"labeled sinkless A:",labeled, flush=True)
unresolved, unsat = [], 0
for row in reps:
    if monotonic()-start > 240:
        break
    ans, witness = test(row, 20000)
    if ans is True:
        print("SAT: rows N for A then B; rows S for A:",witness, flush=True)
        break
    if ans is None:
        unresolved.append(row)
    else:
        unsat += 1
print("UNSAT types:",unsat,"budget-limited:",len(unresolved),
      "elapsed seconds:",round(monotonic()-start,1), flush=True)
if unresolved:
    print("first unresolved:",unresolved[:5])
```
