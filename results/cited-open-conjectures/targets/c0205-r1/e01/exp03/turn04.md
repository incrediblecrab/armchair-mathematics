```python
from collections import Counter
from itertools import combinations
from random import Random
from threading import Timer
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Inverse search for the SAME rematching hypothesis. If some B has optimum
# zero, relabel its right shore by a successful matching. The identity then
# has cost zero, and every nonidentity edge is Hall-critical. Search for
# such seeds by SAT; thin and globally rematch every seed the solver returns.
# A timed-out class is unresolved, never counted as UNSAT.

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def hall(rows):
    n = len(rows)
    nb = [0]*(1<<n)
    for u in range(1,1<<n):
        b = u & -u
        nb[u] = nb[u^b] | rows[b.bit_length()-1]
        if nb[u].bit_count() < min(n,u.bit_count()+3):
            return False
    return True

def passes_without(rows,i,j):
    rows[i] ^= 1<<j
    ok = hall(rows)
    rows[i] ^= 1<<j
    return ok

def thin_and_rematch(raw,rng):
    n = len(raw)
    rows = list(raw)
    assert hall(rows)
    edges = [(i,j) for i,r in enumerate(rows) for j in bits(r) if i!=j]
    redundant_raw = [(i,j) for i,j in edges if passes_without(rows,i,j)]
    order = redundant_raw.copy()
    rng.shuffle(order)
    for i,j in order:
        if passes_without(rows,i,j):
            rows[i] ^= 1<<j
    assert hall(rows)
    dc = [sum(r>>j & 1 for r in rows) for j in range(n)]
    cost = np.full((n,n),n+1,dtype=int)
    forced = []
    for i,r in enumerate(rows):
        for j in bits(r):
            cost[i,j] = int(r.bit_count()==4 and dc[j]==4)
            if passes_without(rows,i,j):
                assert i==j
                forced.append(i)
    for i in forced:
        c = cost[i,i]
        cost[i,:] = cost[:,i] = n+1
        cost[i,i] = c
    ii,m = linear_sum_assignment(cost)
    assert max(cost[ii,m])<=1
    return int(sum(cost[ii,m])),rows,list(map(int,m)),redundant_raw

def certify(rows,m):
    n = len(rows)
    full = (1<<n)-1
    adj = [sum(1<<j for j in range(n) if i!=j and r>>m[j]&1)
           for i,r in enumerate(rows)]
    deg = [(r.bit_count(),sum(a>>i&1 for a in adj)) for i,r in enumerate(adj)]
    assert (3,3) not in deg
    cuts = [sum(1<<i for i in s) for h in range(3) for s in combinations(range(n),h)]
    def reach(u,s,v=-1):
        seen = work = 1<<u
        while work:
            b = work & -work
            i = b.bit_length()-1
            r = adj[i] if i!=u or v<0 else adj[i] & ~(1<<v)
            add = r & ~(s|seen)
            work = (work^b)|add
            seen |= add
        return seen
    for s in cuts:
        assert all(reach(u,s)==full^s for u in bits(full^s))
    witnesses = []
    for u,r in enumerate(adj):
        for v in bits(r):
            for s in cuts:
                if s & ((1<<u)|(1<<v)):
                    continue
                a = reach(u,s,v)
                if not a>>v&1:
                    witnesses.append((u,v,s,a))
                    break
            else:
                raise AssertionError(("noncritical",u,v))
    print("ZERO: B rows, matching, D out-masks, (out,in), strong cuts:",
          rows,m,adj,deg,len(cuts),flush=True)
    print("arc witnesses (tail,head,deleted mask,reachable mask):",witnesses,flush=True)

def search(n,a,b,seconds):
    # X: low-out only, Y: low-in only, Z: high on both sides.
    z = n-a-b
    X,Y,Z = tuple(range(a)),tuple(range(a,a+b)),tuple(range(a+b,n))
    R,C = Y+Z,X+Z
    t = max(0,3-z)
    # q counts X->Y arcs. They contain a t-matching: after removing Z,
    # any cover of these arcs separates the remaining X and Y.
    # Heavy arc count h >= b+4z+q (a<=b), by summing degrees on R.
    # Mader's forest bound gives h <= n+z-1, thus q <= a-2z-1.
    qmax = a-2*z-1
    if qmax<t:
        print("degree/forest exclusion", (n,a,b,z),"q bounds",t,qmax,flush=True)
        return False

    f = (1<<n)-1
    pool = IDPool()
    edge = {(i,j):pool.id(('e',i,j)) for i in range(n) for j in range(n) if i!=j}
    cnf = []
    def card(lits,k,kind):
        cnf.extend(getattr(CardEnc,kind)(lits=lits,bound=k,vpool=pool,
                                         encoding=EncType.seqcounter).clauses)
    for i in range(n):
        card([edge[i,j] for j in range(n) if i!=j],3 if i in X else 4,
             "equals" if i in X else "atleast")
        card([edge[j,i] for j in range(n) if i!=j],3 if i in Y else 4,
             "equals" if i in Y else "atleast")
    heavy = [(i,j) for i in R for j in C if i!=j]
    card([edge[e] for e in heavy],n+z-1,"atmost")
    card([edge[i,j] for i in X for j in Y],qmax,"atmost")
    pinned = [(i,a+i) for i in range(t)]
    cnf.extend([[edge[e]] for e in pinned])
    # Four-cycles on the high shores are forbidden by the same forest theorem.
    for i,j in combinations(R,2):
        for v,w in combinations(C,2):
            es = [(i,v),(i,w),(j,v),(j,w)]
            if all(e in edge for e in es):
                cnf.append([-edge[e] for e in es])

    # Exact strong-3 test: every partition A,S,T, |S|=2, A,T nonempty
    # has an arc A->T. Singleton sides are already handled by degree bounds.
    for S in combinations(range(n),2):
        rem = f ^ sum(1<<i for i in S)
        A = (rem-1)&rem
        while A:
            T = rem^A
            if (min(A.bit_count(),T.bit_count())>=2 and
                not any((A>>i&1) and (T>>j&1) for i,j in pinned)):
                cnf.append([edge[i,j] for i in bits(A) for j in bits(T)])
            A = (A-1)&rem

    # Lex leaders for swaps preserving the designated cross matching.
    groups = [tuple((i,a+i) for i in range(t)),
              tuple((i,) for i in X[t:]),tuple((i,) for i in Y[t:]),
              tuple((i,) for i in Z)]
    for group in groups:
        for first,second in combinations(group,2):
            p = list(range(n))
            for u,v in zip(first,second):
                p[u],p[v] = p[v],p[u]
            pairs = [(x,edge[p[i],p[j]]) for (i,j),x in edge.items()
                     if x<edge[p[i],p[j]]]
            prefix = []
            for h,(x,y) in enumerate(pairs):
                cnf.append(prefix+[-x,y])
                if h+1<len(pairs):
                    nxt = pool.id()
                    cnf.extend([prefix+[x,y,nxt],prefix+[-x,-y,nxt]])
                    prefix = [-nxt]

    def require_critical(solver,e):
        # If e is present, guess the two sides of a directed cut in D-e
        # and at most two deleted vertices. Only e may cross this cut.
        A = [pool.id() for _ in range(n)]
        T = [pool.id() for _ in range(n)]
        S = [pool.id() for _ in range(n)]
        for i in range(n):
            solver.add_clause([A[i],T[i],S[i]])
            solver.add_clause([-A[i],-T[i]])
        solver.append_formula(CardEnc.atmost(lits=S,bound=2,vpool=pool,
                                              encoding=EncType.seqcounter).clauses)
        u,v = e
        solver.add_clause([-edge[e],A[u]])
        solver.add_clause([-edge[e],T[v]])
        for (i,j),x in edge.items():
            if (i,j)!=e:
                solver.add_clause([-A[i],-T[j],-x])

    rng = Random(n*100+a)
    hist = Counter()
    active = set()
    started = monotonic()
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        timer = Timer(seconds,solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            while True:
                result = solver.solve_limited(expect_interrupt=True)
                if result is not True:
                    print("class (n,|X|,|Y|,|Z|)",(n,a,b,z),
                          "UNSAT" if result is False else "TIMEOUT",
                          "q range",(t,qmax),"seed optimum histogram",sorted(hist.items()),
                          "criticality templates",len(active),"of",len(heavy),
                          "conflicts",solver.accum_stats()["conflicts"],
                          "seconds",round(monotonic()-started,2),flush=True)
                    return False
                model = set(solver.get_model())
                raw = [1<<i for i in range(n)]
                for (i,j),v in edge.items():
                    if v in model:
                        raw[i] |= 1<<j
                opt,rows,m,redundant = thin_and_rematch(raw,rng)
                hist[opt] += 1
                if opt==0:
                    certify(rows,m)
                    return True
                new = set(redundant)-active
                assert new and new<=set(heavy)
                for e in sorted(new):
                    require_critical(solver,e)
                active.update(new)
        finally:
            timer.cancel()
            timer.join()

def main():
    for n in (9,10):
        for a in range(4,n//2+1):
            for b in range(a,n-a+1):
                if search(n,a,b,65 if n==9 else 75):
                    return

main()
```
