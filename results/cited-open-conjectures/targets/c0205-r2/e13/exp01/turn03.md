```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

V = tuple(range(14))
X, Y = V[:6], V[6:12]
ALL = (1 << 14) - 1
deletions = [sum(1 << v for v in s) for k in range(3) for s in combinations(V,k)]

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def reach(rows,u,alive):
    seen = todo = 1 << u
    while todo:
        t = todo & -todo
        todo ^= t
        new = rows[t.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def run(heads):
    start = monotonic()
    stop = start + 140
    it,ic = iter(Y),iter(X)
    T = [12 if i==2 else 13 if i==5 else next(it) for i in range(8)]
    C = [12 if i==heads[0] else 13 if i==heads[1] else next(ic) for i in range(8)]
    H = [(T[(j+1)//2],C[j//2]) for j in range(15)]
    pool = IDPool()
    A = {(i,j):pool.id() for i in V for j in V if i!=j and (i in X or j in Y)}
    cnf = []

    def card(ls,k):
        cnf.extend(CardEnc.equals(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    card([A[x,y] for x in X for y in Y],1)
    for u in V:
        card([l for (i,j),l in A.items() if i==u],
             (3 if u in X else 4)-sum(i==u for i,j in H))
        card([l for (i,j),l in A.items() if j==u],
             (3 if u in Y else 4)-sum(j==u for i,j in H))

    # Encode strength completely up front. Any failed deletion of size <2
    # can be enlarged to two vertices while retaining an unreachable pair.
    hrow = [sum(1<<j for i,j in H if i==u) for u in V]
    hout = [0]*(ALL+1)
    for m in range(1,ALL+1):
        t = m & -m
        hout[m] = hout[m^t] | hrow[t.bit_length()-1]
    strength = set()
    for S in deletions[15:]:
        alive = ALL^S
        L = (alive-1)&alive
        while L:
            R = alive^L
            if not (hout[L]&R):
                strength.add(tuple(l for (i,j),l in A.items() if L>>i&1 and R>>j&1))
            L = (L-1)&alive
    cnf.extend(map(list,sorted(strength,key=lambda c:(len(c),c))))

    on = [pool.id() for _ in H]
    for e,(u,v) in enumerate(H):
        L,S,R = [[pool.id() for _ in V] for side in range(3)]
        for i in V:
            l,s,r = L[i],S[i],R[i]
            cnf.extend([[l,s,r],[-l,-s],[-l,-r],[-s,-r],
                        [on[e],-l],[on[e],s if i<2 else -s]])
        card(S,2)
        cnf.extend([[-on[e],L[u]],[-on[e],R[v]]])
        for i,j in H:
            if (i,j)!=(u,v):
                cnf.append([-L[i],-R[j]])
        for (i,j),l in A.items():
            cnf.append([-L[i],-R[j],-l])

    sat = Solver(name='g4',bootstrap_with=cnf)
    def solve(assumptions,seconds):
        budget = min(stop-monotonic(),seconds)
        if budget<=0:
            return None,None
        timer = Timer(budget,sat.interrupt)
        timer.start()
        try:
            ans = sat.solve_limited(assumptions=assumptions,expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            sat.clear_interrupt()
        if ans is not True:
            return ans,None
        pos = set(sat.get_model())
        arcs = sorted(H+[e for e,l in A.items() if l in pos])
        out = [sum(1<<j for i,j in arcs if i==u) for u in V]
        inc = [sum(1<<i for i,j in arcs if j==u) for u in V]
        assert len(arcs)==len(set(arcs))==50
        assert list(map(int.bit_count,out))==[3]*6+[4]*8
        assert list(map(int.bit_count,inc))==[4]*6+[3]*6+[4]*2
        for S in deletions:
            alive = ALL^S
            u = next(bits(alive))
            assert reach(out,u,alive)==reach(inc,u,alive)==alive
        cert = {}
        for i,j in arcs:
            out[i] ^= 1<<j
            for S in deletions:
                if not S&((1<<i)|(1<<j)) and not (reach(out,i,ALL^S)>>j&1):
                    cert[i,j] = tuple(bits(S))
                    break
            out[i] ^= 1<<j
        assert all(e in cert for e in arcs if e not in H)
        assert all(e in cert for e,l in zip(H,on) if l in pos)
        return True,(sum(e in cert for e in H),arcs,cert)

    print("heads",heads,"heavy indices",H,"strength clauses",len(strength),flush=True)
    possible = []
    single = []
    best = None
    def record(m):
        nonlocal best
        if m is not None and (best is None or m[0]>best[0]):
            best = m
    for e in range(15):
        ans,m = solve([v if e==j else -v for j,v in enumerate(on)],3)
        single.append(ans)
        if ans is not False:
            possible.append(e)
        record(m)
    print("individual criticality, bridge free (True=attained, False=impossible):",
          single,flush=True)

    forced = [-on[e] for e in range(15) if e not in possible]
    levels = {}
    def level(k):
        if k not in levels:
            v = pool.id()
            clauses = CardEnc.atleast([on[e] for e in possible],k,vpool=pool,
                                      encoding=EncType.seqcounter).clauses
            for c in clauses:
                sat.add_clause([-v]+c)
            levels[k] = v
        return levels[k]
    if best is None:
        ans,m = solve([-v for v in on],4)
        record(m)
    lo = best[0] if best is not None else -1
    hi = len(possible)
    while lo<hi:
        mid = (hi+lo+1)//2
        ans,m = solve(forced+[level(mid)],16)
        print("global threshold",mid,ans,flush=True)
        if ans is None:
            break
        if ans:
            record(m)
            lo = best[0]
        else:
            hi = mid-1
    print("global maximum interval",lo,hi,flush=True)
    if best is not None:
        k,arcs,cert = best
        print("best model; rows of outgoing neighbours",
              [[j for i,j in arcs if i==u] for u in V],
              "critical heavy index:separator",
              {i:cert[e] for i,e in enumerate(H) if e in cert},flush=True)

    # The preceding turn established a strong baseline for every bridge,
    # hence zero is an attained lower bound for each of the 36 optimizations.
    bounds = []
    for x in X:
        row = []
        for y in Y:
            lb,ub = 0,hi
            while lb<ub:
                mid = (lb+ub+1)//2
                ans,m = solve(forced+[A[x,y],level(mid)],1.5)
                if ans is None:
                    break
                if ans:
                    lb = m[0]
                else:
                    ub = mid-1
            row.append((lb,ub))
        bounds.append(row)
    print("maxima by bridge (rows X0..5, columns Y6..11), exact intervals:",
          bounds,"histogram",dict(Counter(p for row in bounds for p in row)),
          "seconds",round(monotonic()-start,2),flush=True)
    sat.delete()

run((0,7))
run((5,2))
```
