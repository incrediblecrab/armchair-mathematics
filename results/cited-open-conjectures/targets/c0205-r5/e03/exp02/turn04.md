```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# The previous runs give a lower bound of three dispensable arcs per cap.
# Test whether this bound is attainable *after* splicing at order 16.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def reps4():
    seen = bytearray(65536)
    swaps = [(4,15 << (4*i)) for i in range(3)] + [(1,0x1111 << i) for i in range(3)]
    reps = []
    for h in range(65536):
        if seen[h]:
            continue
        reps.append(h)
        seen[h] = 1
        stack = [h]
        while stack:
            a = stack.pop()
            for d,m in swaps:
                x = (a ^ (a >> d)) & m
                b = a ^ x ^ (x << d)
                if not seen[b]:
                    seen[b] = 1
                    stack.append(b)
    assert len(reps) == 317 and sum(seen) == 65536
    return sorted(reps,key=lambda h:(h.bit_count(),h))

def minimal(sets):
    kept = []
    for x in sorted(sets,key=lambda a:(a.bit_count(),a)):
        if not any((y & x) == y for y in kept):
            kept.append(x)
    return kept

def audit(rows,root=None):
    n = len(rows)
    V = range(n)
    full = (1<<n)-1
    arcs = {(i,j) for i in V for j in bits(rows[i])}
    private,avoid = {},{}
    checks = 0
    def reach(u,alive,omit=None):
        seen = todo = 1<<u
        while todo:
            b = todo & -todo
            todo ^= b
            a = b.bit_length()-1
            r = rows[a]
            if omit and a == omit[0]:
                r &= ~(1<<omit[1])
            new = r & alive & ~seen
            todo |= new
            seen |= new
        return seen
    for d in range(3):
        for S in combinations(V,d):
            alive = full ^ sum(1<<v for v in S)
            checks += 1
            assert all(reach(u,alive)==alive for u in bits(alive))
            for u,v in arcs:
                if u in S or v in S or ((u,v) in private and
                        (root is None or root in S or (u,v) in avoid)):
                    continue
                P = reach(u,alive,(u,v))
                if not (P>>v)&1:
                    Q = alive ^ P
                    assert {(a,b) for a,b in arcs if P>>a&1 and Q>>b&1} == {(u,v)}
                    private[u,v] = (S,P)
                    if root not in S:
                        avoid[u,v] = (S,P)
    return checks,sorted(arcs-private.keys()),sorted(e for e in arcs-avoid.keys() if root not in e)

def check_joins(rows):
    m = len(rows)-1
    pred = tuple(i for i in range(1,m+1) if rows[i] & 1)
    succ = tuple(bits(rows[0]))
    inside = {(i,j) for i in range(1,m+1) for j in bits(rows[i]) if j}
    base = inside | {(v+m,u+m) for u,v in inside}
    sig = Counter()
    for f in permutations(pred):
        for g in permutations(succ):
            arcs = base | set(zip(pred,[u+m for u in f])) | set(zip([u+m for u in succ],g))
            rr = tuple(sum(1<<(v-1) for a,v in arcs if a==u) for u in range(1,2*m+1))
            checks,disp,_ = audit(rr)
            sig[tuple((u+1,v+1) for u,v in disp)] += 1
    print("order 16 direct join checks",checks,"arcs",len(arcs),
          "dispensable tuples and multiplicities",dict(sig),flush=True)

def experiment():
    n = 9
    V = range(n)
    A,B = range(1,5),range(5,9)
    L = {(u,v):i+1 for i,(u,v) in enumerate(
         (u,v) for u in V for v in V if u!=v and not (u in B and v in A))}
    lr = [sum(1<<x for (u,v),x in L.items() if u==i) for i in V]
    lc = [sum(1<<x for (u,v),x in L.items() if v==i) for i in V]
    cuts = []
    for S in combinations(V,2):
        rem = 511 ^ sum(1<<u for u in S)
        p = (rem-1)&rem
        while p:
            q = rem^p
            pm,qm = tuple(bits(p)),tuple(bits(q))
            h = sum(1<<(4*(u-5)+v-1) for u in pm if u in B for v in qm if v in A)
            l = sum(1<<L[u,v] for u in pm for v in qm if (u,v) in L)
            if 0 in S:
                a = sum(1<<L[u,0] for u in pm)
                b = sum(1<<L[0,v] for v in qm)
                extra = tuple({a^(1<<i) for i in bits(a)} | {b^(1<<j) for j in bits(b)})
            else:
                extra = (0,)
            cuts.append((h,l,extra))
            p = (p-1)&rem
    start = monotonic()
    stats = Counter()
    unknown = []
    for idx,H in enumerate(reps4()):
        if monotonic()-start > 235:
            print("stopped before orbit",idx,"mask",H,flush=True)
            break
        heavy = [(5+e//4,1+e%4) for e in bits(H)]
        od = [3+(i in B)-sum(u==i for u,v in heavy) for i in V]
        ind = [3+(i in A)-sum(v==i for u,v in heavy) for i in V]
        constraints = list(zip(lr,od))+list(zip(lc,ind))
        cnf = []
        for m,d in constraints:
            xs = tuple(bits(m))
            if not 0 <= d <= len(xs):
                cnf.append([])
                break
            cnf.extend(list(c) for c in combinations(xs,len(xs)-d+1))
            cnf.extend([-x for x in c] for c in combinations(xs,d+1))
        if [] in cnf:
            stats["degree impossible"] += 1
            continue
        avail = {}
        def can_avoid(l):
            if l not in avail:
                avail[l] = all((m & ~l).bit_count() >= d for m,d in constraints)
            return avail[l]
        wsets = {e:set() for e in bits(H)}
        strong = set()
        for h,l,extra in cuts:
            hit = h&H
            if hit & (hit-1) or not can_avoid(l):
                continue
            if not hit:
                strong.add(l)
            else:
                ws = wsets[hit.bit_length()-1]
                for x in extra:
                    if can_avoid(l|x):
                        ws.add(l|x)
        if sum(not ws for ws in wsets.values()) > 3 or 0 in strong:
            stats["cut impossible"] += 1
            continue
        cnf.extend(list(bits(m)) for m in minimal(strong))
        top = max(L.values())
        bad = []
        for ws in wsets.values():
            top += 1
            bad.append(top)
            choices = [top]
            for m in minimal(ws):
                top += 1
                choices.append(top)
                cnf.extend([-top,-x] for x in bits(m))
            cnf.append(choices)
        cnf.extend([-x for x in c] for c in combinations(bad,4))
        with Solver(name="g4",bootstrap_with=cnf) as sol:
            sol.conf_budget(30000)
            sat = sol.solve_limited()
            if sat is None:
                unknown.append(H)
            elif sat:
                pos = set(sol.get_model())
                edges = set(heavy) | {e for e,x in L.items() if x in pos}
                rows = tuple(sum(1<<v for a,v in edges if a==u) for u in V)
                print("order 9 mask",H,"rows",list(map(lambda r:tuple(bits(r)),rows)),
                      "checks, dispensable, internal without root-avoiding cut:",audit(rows,0),flush=True)
                check_joins(rows)
                stats["SAT"] += 1
                break
            else:
                stats["UNSAT"] += 1
    print("liftable target: at most 3 lacking witnesses per copy;",dict(stats),
          "unresolved",unknown,"seconds",round(monotonic()-start,2),flush=True)

experiment()
```
