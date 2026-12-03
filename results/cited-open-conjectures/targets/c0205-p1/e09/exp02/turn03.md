```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def subsets(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def transpose(rows):
    cols = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in subsets(row):
            cols[j] |= 1 << i
    return cols

def failures(rows, k):
    n = len(rows)
    unions = [0] * (1 << n)
    for s in range(1, 1 << n):
        b = s & -s
        unions[s] = unions[s ^ b] | rows[b.bit_length() - 1]
        if s.bit_count() <= n-k and unions[s].bit_count() < s.bit_count()+k:
            yield s, ((1 << n)-1) ^ unions[s]

def profiles(m):
    out = []
    # Minimal braces have >=3 cubic vertices on each side (Thm 2.11).
    for r in range(1, m-2):
        for s in range(r, m-2):
            d = r+s-(m-1)
            if d < 0:
                continue
            # A high row adjacent to a cubic column can be matched to it
            # in a perfect matching. Lemmas 2.1 and 2.4 then inject all its
            # high neighbors into its missing cubic columns. Otherwise there
            # is at most one matched high neighbor to discount. At most d
            # high rows can lack a cubic neighbor in the required near-match.
            # Sum degree bounds on high rows, then count edges at high cols:
            # 4s <= r(m-s)+d +3(m-r)-3(m-s).
            if r*(m-s-2) < m-1 or s*(m-r-2) < m-1:
                continue
            # The low-low block has matching number >= max(0,3-d):
            # deleting the rows of a smaller vertex cover violates Hall.
            qmin = max(0, 3-d)
            hmin = s+3*(r+s-m)+qmin
            if hmin <= r+s-1:
                out.append((r,s,d,qmin,hmin))
    return out

def solve_profile(m, profile, seconds, quota):
    r,s,d,qmin,hmin = profile
    start = monotonic()
    pool = IDPool()
    fresh = pool.id
    clauses = []
    def add(lits):
        clauses.append(list(lits))
    def card(lits, kind, n, gate=None):
        lits = list(lits)
        if kind == "ge" and n <= 0 or kind == "le" and n >= len(lits):
            return
        if kind == "ge" and n > len(lits) or kind == "le" and n < 0:
            add([] if gate is None else [-gate])
            return
        fn = CardEnc.atleast if kind == "ge" else CardEnc.atmost
        cs = fn(lits, bound=n, vpool=pool, encoding=EncType.seqcounter).clauses
        clauses.extend(cs if gate is None else [[-gate]+c for c in cs])
    def lex(a,b):
        # a >= b, lexicographically with 1 first.
        p = None
        for x,y in zip(a,b):
            pre = [] if p is None else [-p]
            add(pre+[x,-y])
            t = fresh()
            add(pre+[-x,-y,t])
            add(pre+[x,y,t])
            p = t
    A = [[fresh() for j in range(m)] for i in range(m)]
    B = list(map(list, zip(*A)))
    for T,h,g in [(A,r,s),(B,s,r)]:
        exceptional = []
        for i,row in enumerate(T):
            card(row,"ge",4 if i<h else 3)
            if i>=h:
                card(row,"le",3)
            else:
                z = fresh()
                exceptional.append(z)
                for e in row[g:]:
                    add([-z,-e])
                add([z]+row[g:])
                card(row+[-z],"le",m-g+1)
        card(exceptional,"le",d)
        for i in range(1,m):
            if i != h:
                lex(T[i-1],T[i])
    H = [A[i][j] for i in range(r) for j in range(s)]
    card(H,"le",r+s-1)
    card(H,"ge",hmin)
    card([A[i][j] for i in range(r,m) for j in range(s,m)],"ge",qmin)
    for u,v in combinations(range(r),2):
        for j,k in combinations(range(s),2):
            add([-A[u][j],-A[v][j],-A[u][k],-A[v][k]])
    mc = [[] for _ in range(m)]
    omitted = []
    for i in range(m):
        omit = fresh()
        omitted.append(omit)
        mr = [omit]
        for j in range(m):
            if i<r or j<s:
                x = fresh()
                mr.append(x)
                mc[j].append(x)
                add([-x,A[i][j]])
        add(mr)
        card(mr,"le",1)
    card(omitted,"le",1)
    add(omitted)
    for col in mc:
        card(col,"le",1)
    # A critical high-high edge is the only edge in a rectangle with
    # nonempty sides of total size m-1. In a contraction avoiding that
    # edge, Lemma 2.4 gives a cubic row and a cubic column in the sides.
    for u in range(r):
        for v in range(s):
            e = A[u][v]
            X = {i:fresh() for i in range(m) if i!=u}
            Y = {j:fresh() for j in range(m) if j!=v}
            add([-e]+[X[i] for i in range(r,m)])
            add([-e]+[Y[j] for j in range(s,m)])
            card(list(X.values())+list(Y.values()),"ge",m-3,e)
            for i,x in X.items():
                add([-x,-A[i][v]])
            for j,y in Y.items():
                add([-y,-A[u][j]])
            for i,x in X.items():
                for j,y in Y.items():
                    add([-x,-y,-A[i][j]])
    hits = []
    bad_models = 0
    with Solver(name="cadical195", bootstrap_with=clauses) as sol:
        # Conflict budgets also work without asynchronous interrupts.
        while monotonic()-start < seconds:
            sol.conf_budget(3000)
            ok = sol.solve_limited()
            if ok is None:
                continue
            if not ok:
                return "UNSAT" if not hits else "exhausted", bad_models, hits
            pos = {x for x in sol.get_model() if x>0}
            rows = tuple(sum(1<<j for j in range(m) if A[i][j] in pos)
                         for i in range(m))
            bad = list(failures(rows,2))
            if bad:
                bad_models += 1
                for X,Y in bad:
                    # Each (|X|,m-1-|X|) zero rectangle must be hit.
                    for J in combinations(subsets(Y),m-1-X.bit_count()):
                        sol.add_clause([A[i][j] for i in subsets(X) for j in J])
                continue
            for i,row in enumerate(rows):
                for j in subsets(row):
                    g = list(rows)
                    g[i] ^= 1<<j
                    assert next(failures(g,2),None) is not None
            hits.append(rows)
            print("PASS",m,profile,rows,flush=True)
            if len(hits)>=quota:
                return "quota",bad_models,hits
            sol.add_clause([-A[i][j] for i in range(m) for j in subsets(rows[i])])
    return "budget",bad_models,hits

for m in (10,11):
    ps = profiles(m)
    print("order",m,"profiles (r,s,d,qmin,hmin)",ps,flush=True)
    found = []
    for p in ps:
        status, bad, hits = solve_profile(m,p,100/len(ps),2-len(found))
        found.extend(hits)
        print(m,p[:2],status,"Hall-rejected models",bad,flush=True)
        if len(found)==2:
            break
    print("order",m,"passing seed masks",found,flush=True)
```
