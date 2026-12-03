```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

# A token (r,t) is the t-th occurrence of rank r, not a fixed vertex position.
# Start with two-rank AP constraints. Separate all other AP clauses against
# actual total orders; an UNSAT subset already certifies the full instance.
@lru_cache(None)
def pair_table(m, n):
    table = []
    for left in combinations(range(m+n), m):
        L = set(left)
        a = b = 0
        word = []
        for i in range(m+n):
            if i in L:
                word.append(a)
                a += 1
            else:
                word.append(m+b)
                b += 1
        clauses = set()
        for u,v,w,x,y,z in combinations(word, 6):
            path = [(u,z),(v,z),(v,y),(w,y),(w,x)]
            # Each edge is written earlier endpoint first. Only rising
            # cross-rank edges can be red.
            c = frozenset((i,j) for i,j in path if i < m <= j)
            if not c:
                break
            clauses.add(c)
        else:
            minimal = tuple(sorted((tuple(sorted(c)) for c in clauses
                              if not any(d < c for d in clauses))))
            table.append((tuple(word), minimal))
    return table

def run(sizes, seconds):
    ranks = [r for r,m in enumerate(sizes) for _ in range(m)]
    V = range(23)
    groups = [[i for i in V if ranks[i] == r] for r in range(5)]
    F = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def clause(*xs):
        s = set(xs)
        if 1 in s or any(-x in s for x in s):
            return
        s.discard(-1)
        F.append(sorted(s, key=abs))
    O, R = {}, {}
    for i,j in combinations(V,2):
        o = 1 if ranks[i] == ranks[j] else var()
        O[i,j], O[j,i] = o,-o
        r = -1 if ranks[i] == ranks[j] else var()
        R[i,j] = R[j,i] = r
        clause(-r,o)
    for i,j,k in combinations(V,3):
        clause(-O[i,j],-O[j,k],O[i,k])
        clause(O[i,j],O[j,k],-O[i,k])
    for a,b,c,d,e in product(*groups):
        clause(-R[a,b],-R[b,c],-R[c,d],-R[d,e],-R[a,e])
    for a,b in combinations(range(5),2):
        g = groups[a]+groups[b]
        selectors = []
        common = None
        for word, cs in pair_table(sizes[a],sizes[b]):
            t = var()
            selectors.append(t)
            consequences = set()
            for u,v in zip(word,word[1:]):
                consequences.add((O[g[u],g[v]],))
            for c in cs:
                consequences.add(tuple(R[g[u],g[v]] for u,v in c))
            for c in sorted(consequences):
                clause(-t,*c)
            common = consequences if common is None else common & consequences
        for c in sorted(common or ()):
            clause(*c)
        clause(*selectors)

    start = monotonic()
    cuts = rounds = 0
    with Glucose4(bootstrap_with=F) as s:
        while monotonic()-start < seconds:
            timer = Timer(max(.01, seconds-(monotonic()-start)), s.interrupt)
            timer.start()
            try:
                ans = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                s.clear_interrupt()
            if ans is None:
                break
            if not ans:
                # Replay a fresh, assumption-free proof against precisely
                # the original constraints and separated tuple clauses.
                with Glucose4(bootstrap_with=F, with_proof=True) as p:
                    assert not p.solve()
                    proof = p.get_proof() or []
                checked = 0
                with Minisat22(bootstrap_with=F) as check:
                    for line in proof + ["0"]:
                        if line.startswith("d"):
                            continue
                        ints = list(map(int,line.split()))
                        assert ints[-1] == 0
                        c = ints[:-1]
                        ok,_ = check.propagate(assumptions=[-x for x in c])
                        assert not ok, ("non-RUP",checked,c)
                        checked += 1
                        if not c or not check.add_clause(c,no_return=False):
                            break
                    else:
                        raise AssertionError("no contradiction")
                h = sha256(("\n".join(proof)+"\n").encode()).hexdigest()[:16]
                print(sizes,"UNSAT, RUP checked",checked,"proof hash",h,
                      "rounds/cuts",rounds,cuts,flush=True)
                return "UNSAT"
            model = set(s.get_model())
            order = sorted(V,key=lambda i: sum(O[j,i] in model for j in V if i!=j))
            pos = {v:i for i,v in enumerate(order)}
            assert all(O[i,j] in model for i,j in combinations(order,2))
            new = set()
            for a,b,c,d,e,f in combinations(order,6):
                path = (R[a,f],R[b,f],R[b,e],R[c,e],R[c,d])
                if any(x in model for x in path):
                    continue
                q = (a,b,c,d,e,f)
                guard = [-O[u,v] for u,v in zip(q,q[1:])]
                new.add(tuple(sorted(set(path+tuple(guard))-{-1})))
            if not new:
                edges = list(combinations(V,2))
                mask = sum(1<<t for t,(i,j) in enumerate(edges)
                           if R[order[i],order[j]] in model)
                red = {ij for t,ij in enumerate(edges) if mask>>t & 1}
                bad5 = sum(all(ij in red for ij in ((a,b),(b,c),(c,d),(d,e),(a,e)))
                           for a,b,c,d,e in combinations(V,5))
                bad6 = sum(all(ij not in red for ij in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in combinations(V,6))
                dp = []
                for j in V:
                    dp.append(1+max((dp[i] for i in range(j) if (i,j) in red),default=0))
                assert (bad5,bad6,max(dp)) == (0,0,5)
                print("WITNESS",hex(mask),"counts",bad5,bad6,"true ranks",dp,flush=True)
                return "SAT"
            for c in sorted(new):
                assert all(x not in model for x in c)
                F.append(list(c))
                s.add_clause(c)
            cuts += len(new)
            rounds += 1
        print(sizes,"UNKNOWN","rounds/cuts",rounds,cuts,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        return "UNKNOWN"

profiles = [tuple(5-(i==a)-(i==b) for i in range(5))
            for a in range(5) for b in range(a,5)]
print("feasible two-rank interleavings:",
      {(a,b):len(pair_table(a,b)) for a,b in sorted({
          (p[i],p[j]) for p in profiles for i,j in combinations(range(5),2)})},
      flush=True)
results = []
for p in profiles:
    results.append(run(p,8))
    if results[-1] == "SAT":
        break
print("totals",{x:results.count(x) for x in set(results)},flush=True)
```
