```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def exact_degree(clauses, xs, d):
    if not 0 <= d <= len(xs):
        clauses.append([])
        return
    clauses.extend([-v for v in c] for c in combinations(xs, d + 1))
    clauses.extend(list(c) for c in combinations(xs, len(xs) - d + 1))

def heavy_shapes(t):
    # Sort rows, then minimize over column permutations. No forest bound assumed.
    maps = [[sum(1 << p[j] for j in bits(x)) for x in range(1 << t)]
            for p in permutations(range(t))]
    for rows in combinations_with_replacement(range(1 << t), t):
        if all(tuple(sorted(m[x] for x in rows)) >= rows for m in maps):
            yield rows

def audit(rows):
    n = len(rows)
    full = (1 << n) - 1
    arcs = {(i,j) for i in range(n) for j in bits(rows[i])}
    pred = sum(1 << i for i in range(n) if rows[i] & 1)
    private, avoiding, liftable = set(), set(), set()
    for d in range(3):
        for st in combinations(range(n), d):
            s = sum(1 << x for x in st)
            rem = full ^ s
            p = (rem - 1) & rem
            while p:
                q = rem ^ p
                one = None
                more = False
                for i in bits(p):
                    h = rows[i] & q
                    if h:
                        if one is not None or h & (h - 1):
                            more = True
                            break
                        one = (i, h.bit_length() - 1)
                assert more or one is not None, ("not strong", rows, st, p)
                if d == 2 and not more:
                    private.add(one)
                    if not s & 1:
                        avoiding.add(one)
                    if (not s & 1 or (p & pred).bit_count() <= 1
                            or (q & rows[0]).bit_count() <= 1):
                        liftable.add(one)
                p = (p - 1) & rem
    assert private == arcs, ("not minimal", arcs - private)
    interior = {(i,j) for i,j in arcs if i and j}
    return sorted(interior - avoiding), sorted(interior - liftable)

def search(t):
    start = monotonic()
    n = 2*t+1
    V = range(n)
    A, B = range(1,t+1), range(t+1,n)
    full = (1 << n) - 1
    ob = [4 if i in B else 3 for i in V]
    ib = [4 if i in A else 3 for i in V]
    light = {(i,j): 1+i*n+j for i in V for j in V
             if i != j and not (i in B and j in A)}
    hout = [sum(1 << j for j in V if (i,j) in light) for i in V]
    hin = [sum(1 << i for i in V if (i,j) in light) for j in V]
    cuts = []
    for st in combinations(V,2):
        rem = full ^ sum(1 << i for i in st)
        p = (rem-1) & rem
        while p:
            q = rem ^ p
            hm = sum(1 << ((i-t-1)*t+j-1) for i in B if p>>i&1
                     for j in A if q>>j&1)
            ls = tuple(light[i,j] for i in bits(p) for j in bits(q) if (i,j) in light)
            cuts.append((p,q,hm,ls,0 in st))
            p = (p-1) & rem

    stats, by_h = Counter(), Counter()
    best, unresolved = [], []
    for shape in heavy_shapes(t):
        H = sum(x << (r*t) for r,x in enumerate(shape))
        ho = [shape[i-t-1]<<1 if i in B else 0 for i in V]
        od = [ob[i] - ho[i].bit_count() for i in V]
        idg = [ib[j] - sum(x>>j&1 for x in ho) for j in V]
        stats["shapes"] += 1
        if any(not 0 <= od[i] <= hout[i].bit_count()
               or not 0 <= idg[i] <= hin[i].bit_count() for i in V):
            stats["degree_impossible"] += 1
            continue
        noout = [sum(1<<i for i in V if (hout[i] & ~q).bit_count() < od[i])
                 for q in range(full+1)]
        noin = [sum(1<<j for j in V if (hin[j] & ~p).bit_count() < idg[j])
                for p in range(full+1)]
        witnesses = {e: [] for e in bits(H)}
        strong = []
        for p,q,hm,ls,zcut in cuts:
            h = H & hm
            if h & (h-1) or p & noout[q] or q & noin[p]:
                continue
            if not h:
                strong.append(ls)
            else:
                witnesses[h.bit_length()-1].append((ls,p,q,zcut))
        if not all(witnesses.values()):
            stats["heavy_without_possible_cut"] += 1
            continue
        clauses = list(strong)
        for i in V:
            exact_degree(clauses, [light[i,j] for j in bits(hout[i])], od[i])
            exact_degree(clauses, [light[j,i] for j in bits(hin[i])], idg[i])
        top = n*n+1
        root_rules = []
        for ws in witnesses.values():
            choices = []
            for ls,p,q,zcut in ws:
                top += 1
                w = top
                choices.append(w)
                clauses.extend([-w,-v] for v in ls)
                if zcut:
                    root_rules.append((w,p,q))
            clauses.append(choices)
        def extract(model):
            pos = {x for x in model if x > 0}
            return tuple(ho[i] | sum(1<<j for j in bits(hout[i]) if light[i,j] in pos)
                         for i in V)
        with Solver(name="g4", bootstrap_with=clauses) as sol:
            sol.conf_budget(30000)
            sat = sol.solve_limited()
            if sat is None:
                unresolved.append(("ordinary",shape))
                continue
            if not sat:
                stats["ordinary_UNSAT"] += 1
                continue
            stats["ordinary_SAT"] += 1
            by_h[H.bit_count()] += 1
            models = [extract(sol.get_model())]
            for w,p,q in root_rules:
                top += 1
                for u,v in combinations(bits(p),2):
                    sol.add_clause([-w,top,-light[u,0],-light[v,0]])
                for u,v in combinations(bits(q),2):
                    sol.add_clause([-w,-top,-light[0,u],-light[0,v]])
            sol.conf_budget(50000)
            good = sol.solve_limited()
            if good is None:
                unresolved.append(("liftable",shape))
            elif good:
                stats["liftable_SAT"] += 1
                models.append(extract(sol.get_model()))
            else:
                stats["liftable_UNSAT"] += 1
            for rows in set(models):
                raw, lost = audit(rows)
                assert [r.bit_count() for r in rows] == ob
                assert [sum(r>>i&1 for r in rows) for i in V] == ib
                if rows == models[-1] and good:
                    assert not lost
                best.append((len(raw),len(lost),rows,raw,lost))
            if good:
                print("JOIN CANDIDATE",n,models[-1],flush=True)
                break
        if monotonic()-start > 115:
            stats["outer_time_stop"] += 1
            break
    print("order",n,"counts",dict(stats),"ordinary SAT shapes by heavy count",dict(by_h),
          "unresolved",unresolved,"seconds",round(monotonic()-start,2),flush=True)
    for _,__,rows,raw,lost in sorted(best)[:5]:
        print("rows", [tuple(bits(r)) for r in rows],
              "no root-avoiding cut",raw,"no liftable cut",lost,flush=True)

search(3)
search(4)
```
