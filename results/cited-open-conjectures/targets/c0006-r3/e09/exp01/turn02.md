```python
from itertools import combinations
from multiprocessing import get_context
from time import monotonic, sleep
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver, SolverNames

A = "ABCDE"
pairs = ("AB", "AC", "BE", "CD", "DE")
blue = {a: {a} for a in A}
for a, b in pairs:
    blue[a].add(b)
    blue[b].add(a)

def score(w):
    R = [1] * len(w)
    best = 1
    for i in reversed(range(len(w))):
        L = 1
        for j in range(i+1, len(w)):
            if w[j] in blue[w[i]]:
                L, R[j] = max(L, R[j]+1), max(R[j], L+1)
        best = max(best, L)
    return best

def ranks(t):
    ans = []
    for gap in range(2*t+1):
        order = list(range(1, 2*t+1))
        order.insert(gap, 0)
        p = [order[h//2] if h%2 == 0 else order[-1-h//2]
             for h in range(2*t+1)]
        k = p.index(0)
        ans.append(tuple(p[u] for u in (k-1, k+1) if 0 <= u < len(p)))
    return ans

def passes(w, rr):
    for K in pairs:
        proj = [c for c in w if c in K]
        gap = 0
        for c in w:
            if c in K:
                gap += 1
            elif all(proj[r-1] in blue[c] for r in rr[gap]):
                return False
    return True

def run(t, control=False):
    n, size = 5*t, 2*t
    cap = size + int(control)
    rr = ranks(t)
    pool = IDPool(start_from=2)
    new = pool.id
    clauses = [[1]]
    def add(*xs):
        if 1 not in xs:
            clauses.append([x for x in xs if x != -1])

    X = [{a:new() for a in A} for i in range(n)]
    for row in X:
        add(*row.values())
        for u,v in combinations(row.values(),2):
            add(-u,-v)
    for a in A:
        clauses.extend(CardEnc.atmost([row[a] for row in X], bound=t,
                                     vpool=pool, encoding=EncType.seqcounter).clauses)
    if control:
        seed = "AB"*t + "E"*t + "D" + "DC"*(t-1)
        pin = next(w for i in range(n)
                   if score(w := seed[:i]+"C"+seed[i:]) == cap)
        for i,a in enumerate(pin):
            add(X[i][a])
    else:
        add(X[0]["A"])
        for i in range(n):
            add(-X[i]["C"], *(X[j]["B"] for j in range(i)))

    M, P = {}, {}
    for K in pairs:
        a,b = K
        m = M[K] = [new() for i in range(n)]
        # p[i][r] means at least r occurrences of K in positions [0,i).
        p = P[K] = []
        for i in range(n+1):
            lo,hi = max(0,size-(n-i)), min(i,size)
            p.append([1 if r <= lo else -1 if r > hi else new()
                      for r in range(size+2)])
        Z = [None] + [new() for _ in range(size)]
        for i in range(n):
            xa,xb,z = X[i][a],X[i][b],m[i]
            add(-xa,z)
            add(-xb,z)
            add(-z,xa,xb)
            for r in range(1,size+1):
                u,v,h = p[i][r],p[i][r-1],p[i+1][r]
                add(-u,h)
                add(-v,-z,h)
                add(-h,u,v)
                add(-h,u,z)
            if control:
                continue
            for g in range(max(0,size-(n-i)),min(i,size)+1):
                guard = (-p[i][g], p[i][g+1])
                if g < size:
                    add(*guard,-xa,Z[g+1])
                    add(*guard,-xb,-Z[g+1])
                for c in A:
                    if c not in K and (blue[c] & set(K)):
                        add(*guard,-X[i][c],
                            *(-Z[r] if a in blue[c] else Z[r] for r in rr[g]))

    B = {}
    for i,j in combinations(range(n),2):
        z = B[i,j] = new()
        for a in A:
            add(-X[i][a],z,*(X[j][c] for c in A if c not in blue[a]))
            add(-X[i][a],-z,*(X[j][c] for c in A if c in blue[a]))

    # Grow a left-start path from the outside inward. Allocate a whole
    # layer BEFORE referencing its skip transitions: the previous run's
    # increasing-i loop missed right-start skips to as-yet unallocated states.
    prev = {}
    for h in range(2,cap+2):
        odd = h%2
        nl,nr = (h+1)//2,h//2
        cur = {(i,j):(new() if h <= cap else -1)
               for i in range(nl-1,n)
               for j in range(i+1,n-nr+1)}
        for (i,j),f in cur.items():
            skip = (i,j+1) if odd else (i-1,j)
            add(-cur.get(skip,-1),f)
            pred = (i-1,j) if odd else (i,j+1)
            g = 1 if h == 2 else prev.get(pred,-1)
            add(-B[i,j],-g,f)

            # The last vertex is i (odd) or j (even). A copy represented
            # by f can append ALL vertices of any incident blue type clique
            # in (i,j), starting on the required side, irrespective of order.
            allowance = cap-h
            if h > cap or j-i-1 <= allowance:
                continue
            end = i if odd else j
            for K in pairs:
                p = P[K]
                # prefix[j] - prefix[i+1] <= allowance, conditionally.
                for r in range(allowance+1,size+1):
                    add(-f,-M[K][end],-p[j][r],p[i+1][r-allowance])
        prev = cur

    tag = "positive control" if control else "unrestricted"
    solver = "cadical195" if hasattr(SolverNames,"cadical195") else "g4"
    print("BUILT",tag,t,solver,pool.top,len(clauses),flush=True)
    with Solver(name=solver, bootstrap_with=clauses) as s:
        del clauses
        tic = monotonic()
        result = s.solve()
        seconds = round(monotonic()-tic,2)
        if not result:
            assert not control
            print("FULL UNSAT",t,seconds,s.accum_stats(),flush=True)
            return
        model = set(s.get_model())
        w = "".join(next(a for a in A if row[a] in model) for row in X)
        v = score(w)
        balanced = all(w.count(a) == t for a in A)
        reds = sum(not any(w[y] in blue[w[x]] for x,y in ((i,j),(i,k),(j,k)))
                   for i,j,k in combinations(range(n),3))
        print("MODEL",tag,t,w,"maximum",v,"red triangles",reds,
              "balanced",balanced,"clique filter passes",passes(w,rr),flush=True)
        assert v <= cap and balanced and reds == 0
        assert control or passes(w,rr)

if __name__ == "__main__":
    ctx = get_context("fork")
    # Wall-clock cutoffs, including construction. A cutoff is UNKNOWN, not UNSAT.
    jobs = [(4,True,12),(3,False,30),(4,False,115),(5,False,110),
            (6,False,65),(7,False,55),(8,False,55)]
    live = []
    end = monotonic()+275
    while (jobs or live) and monotonic() < end:
        while jobs and len(live)<2:
            t,ctrl,seconds = jobs.pop(0)
            p = ctx.Process(target=run,args=(t,ctrl))
            p.start()
            live.append((p,t,ctrl,monotonic()+seconds))
        for item in live[:]:
            p,t,ctrl,deadline = item
            if not p.is_alive():
                p.join()
                if p.exitcode:
                    print("WORKER ERROR",t,ctrl,p.exitcode,flush=True)
                live.remove(item)
            elif monotonic() >= deadline:
                p.terminate()
                p.join()
                print("UNKNOWN (time limit)",t,ctrl,flush=True)
                live.remove(item)
        sleep(.1)
    for p,t,ctrl,_ in live:
        p.terminate()
        p.join()
        print("UNKNOWN (batch time limit)",t,ctrl,flush=True)
```
