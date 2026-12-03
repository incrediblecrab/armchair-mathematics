```python
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from time import monotonic

import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.card import ITotalizer
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def transpose(R):
    C = [0] * len(R)
    for i, r in enumerate(R):
        for j in bits(r):
            C[j] |= 1 << i
    return C

def match(rows, cols):
    mate = {}
    def aug(i, seen):
        for j in bits(rows[i] & cols):
            if j not in seen:
                seen.add(j)
                if j not in mate or aug(mate[j], seen):
                    mate[j] = i
                    return True
        return False
    return sum(aug(i, set()) for i in range(len(rows)))

def strip(n, seed):
    g = Random(320000*n + seed)
    F = (1 << n) - 1
    # Every block sees its own columns and the next three cyclically.
    # This contains all shifts 0,1,2,3, with tight expansion on block intervals.
    k = g.randint(2, min(5, n//3))
    widths = [2]*k
    for _ in range(n-2*k):
        widths[g.randrange(k)] += 1
    R, off = [], 0
    for s in widths:
        r = sum(1 << ((off+j) % n) for j in range(min(n,s+3)))
        R.extend([r]*s)
        off += s
    C = transpose(R)
    h = g.randint(4,n//2)
    hr = set(g.sample(range(n),h))
    hc = set(g.sample(range(n),h))
    E = [(i,j) for i,r in enumerate(R) for j in bits(r)]
    g.shuffle(E)
    mode = seed % 4
    if mode == 0:
        E.sort(key=lambda e: int((e[0] in hr) != (e[1] in hc)))
    elif mode in (1,2):
        def key(e):
            a,b = e[0] in hr,e[1] in hc
            return 2 if a != b else int(a == (mode == 1))
        E.sort(key=key)
    for i,j in E:
        a,b = R[i].bit_count(),C[j].bit_count()
        if min(a,b) == 4:
            continue
        need = n+3-(a+b-2)
        if need <= 0 or match([R[t] for t in bits(F ^ C[j])], F ^ R[i]) >= need:
            R[i] ^= 1 << j
            C[j] ^= 1 << i
    return R,C,widths

PC = {}
def witnesses(R,C):
    n = len(R)
    F = (1 << n)-1
    if n not in PC:
        PC[n] = np.fromiter((i.bit_count() for i in range(F+1)),np.int16)
    pc = PC[n]
    U = np.zeros(F+1,dtype=np.int32)
    for i,r in enumerate(R):
        b = 1 << i
        U[b:2*b] = U[:b] | r
    domain = (pc >= 1) & (pc <= n-3)
    surplus = pc[U]-pc
    assert np.all(surplus[domain] >= 3)
    W = {(i,j):[] for i,r in enumerate(R) for j in bits(r)}
    for z in np.flatnonzero((surplus == 3) & (pc >= 2) & (pc < n-3)):
        X = int(z)
        N = int(U[z])
        for j in bits(N):
            t = X & C[j]
            if t and t & (t-1) == 0:
                W[t.bit_length()-1,j].append((X,(F ^ N) | (1 << j)))
    assert all(w or min(R[i].bit_count(),C[j].bit_count()) == 4
               for (i,j),w in W.items())
    return W

def optimize(R,C,W):
    n = len(R)
    F = (1 << n)-1
    lowR = [r.bit_count() == 4 for r in R]
    lowC = [c.bit_count() == 4 for c in C]
    # If a low-to-high edge has no nonsingleton witness, its row
    # must be paired on an H-edge. Dually for high-to-low edges.
    fr = {i for (i,j),w in W.items() if not w and lowR[i] and not lowC[j]}
    fc = {j for (i,j),w in W.items() if not w and lowC[j] and not lowR[i]}
    def cost(i,j):
        return int(lowR[i] and lowC[j] and (i,j) in W)
    def assignment(edge_only):
        mat = [[cost(i,j) if (i,j) in W or
                (not edge_only and i not in fr and j not in fc) else n+1
                for j in range(n)] for i in range(n)]
        _,cols = linear_sum_assignment(mat)
        p = list(map(int,cols))
        val = sum(mat[i][j] for i,j in enumerate(p))
        assert val <= n
        return val,p
    edgeopt,best = assignment(True)
    ub = edgeopt
    forced,_ = assignment(False)
    lb = forced
    if lb < ub:
        var = lambda i,j: 1+i*n+j
        top = n*n
        with Solver(name='g4') as sol:
            for i in range(n):
                for vs in ([var(i,j) for j in range(n)], [var(j,i) for j in range(n)]):
                    sol.add_clause(vs)
                    for a,b in combinations(vs,2):
                        sol.add_clause([-a,-b])
            for i in fr:
                sol.add_clause([var(i,j) for j in bits(R[i])])
            for j in fc:
                sol.add_clause([var(i,j) for i in bits(C[j])])
            for (i,j),ws in W.items():
                opts = {var(i,j)}
                if lowR[i]:
                    opts.update(var(i,t) for t in bits(R[i]))
                if lowC[j]:
                    opts.update(var(t,j) for t in bits(C[j]))
                for X,Y in ws:
                    top += 1
                    opts.add(top)
                    if X.bit_count() <= Y.bit_count():
                        for a in bits(X):
                            sol.add_clause([-top] + [var(a,b) for b in bits(F ^ Y)])
                    else:
                        for b in bits(Y):
                            sol.add_clause([-top] + [var(a,b) for a in bits(F ^ X)])
                sol.add_clause(sorted(opts))
            bad = [var(i,j) for i,j in W if cost(i,j)]
            with ITotalizer(lits=bad,ubound=ub-1,top_id=top) as tt:
                sol.append_formula(tt.cnf.clauses)
                while lb < ub:
                    # Test zero first whenever the forced-incidence bound permits it.
                    k = 0 if lb == 0 else (lb+ub-1)//2
                    sol.conf_budget(18000)
                    ans = sol.solve_limited(assumptions=[-tt.rhs[k]])
                    if ans is None:
                        break
                    if not ans:
                        lb = k+1
                    else:
                        model = set(sol.get_model())
                        best = [next(j for j in range(n) if var(i,j) in model) for i in range(n)]
                        ub = sum(cost(i,j) for i,j in enumerate(best))
                        assert lb <= ub <= k
    return forced,lb,ub,edgeopt,best

def audit(R,p,emit=False):
    n = len(p)
    F = (1 << n)-1
    A = [sum(1 << j for j in range(n) if i != j and (R[i] >> p[j]) & 1)
         for i in range(n)]
    B = transpose(A)
    deg = [(B[i].bit_count(),A[i].bit_count()) for i in range(n)]
    def reach(M,x,alive):
        seen = front = 1 << x
        while front:
            u = 0
            for i in bits(front):
                u |= M[i]
            front = u & alive & ~seen
            seen |= front
        return seen
    dels = [sum(1 << i for i in s) for k in range(3) for s in combinations(range(n),k)]
    for S in dels:
        alive = F ^ S
        root = next(bits(alive))
        assert reach(A,root,alive) == reach(B,root,alive) == alive
    arcs = [(x,y) for x,r in enumerate(A) for y in bits(r)]
    cuts = []
    for x,y in arcs:
        A[x] ^= 1 << y
        for S in dels:
            if S & ((1 << x) | (1 << y)):
                continue
            X = reach(A,x,F ^ S)
            if not (X >> y) & 1:
                break
        else:
            raise AssertionError(("noncritical",x,y))
        A[x] ^= 1 << y
        Y = F ^ (X | S)
        assert [(a,b) for a in bits(X) for b in bits(A[a] & Y)] == [(x,y)]
        cuts.append((x,y,S,X))
    if emit:
        print("COUNTEREXAMPLE row masks",R,"p",p,"arcs",arcs,"(in,out)",deg,
              "deletion sets",len(dels),"cuts (tail,head,S mask,X mask)",cuts)
    return len(dels),len(cuts),deg.count((3,3))

start = monotonic()
stats = defaultdict(Counter)
hist = Counter()
first_gain = None
record = None
stop = False
for seed in range(600):
    for n in range(10,17):
        R,C,widths = strip(n,seed)
        t = stats[n]
        t["generated"] += 1
        hr = sum(1 << i for i,r in enumerate(R) if r.bit_count()>4)
        hc = sum(1 << j for j,c in enumerate(C) if c.bit_count()>4)
        if match([r for r in R if r.bit_count()==4],hc) >= 4 and \
           match([c for c in C if c.bit_count()==4],hr) >= 4:
            t["screened_in"] += 1
            W = witnesses(R,C)
            forced,lb,ub,edgeopt,p = optimize(R,C,W)
            t["zero_excluded_by_forced_incidence"] += int(forced>0)
            t["zero_excluded_total"] += int(lb>0)
            t["exact_optimum"] += int(lb==ub)
            t["strict_improvement_over_H_matching"] += int(ub<edgeopt)
            hist[lb,ub] += 1
            if record is None or ub < record[0] or (ub < edgeopt and first_gain is None):
                audited = audit(R,p,emit=ub==0)
                assert audited[2] == ub
                obj = (ub,n,seed,widths,R,p,forced,lb,edgeopt,audited)
                if record is None or ub < record[0]:
                    record = obj
                if ub < edgeopt and first_gain is None:
                    first_gain = obj
            if ub == 0:
                stop = True
        if stop or monotonic()-start > 210:
            stop = True
            break
    if stop:
        break
for n,t in sorted(stats.items()):
    print(n,dict(t))
print("all screened bases: (lower,upper) bounds on min # (3,3):", sorted(hist.items()))
print("record and first strict gain: (upper,n,seed,widths,row masks,p,forced lower,final lower,H-matching optimum,audit)")
print(record)
print(first_gain)
```
