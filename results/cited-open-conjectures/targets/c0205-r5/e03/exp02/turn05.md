```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

pending_masks = [13726,13741,6014,6078,6126,13278,13694,13758,13806,14204,
                 14268,14285,13807,14269,14302,15838,15855,30653,31710]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cap_audit(rows):
    n = len(rows)
    full = (1 << n)-1
    pred = sum(1 << i for i,r in enumerate(rows) if r & 1)
    internal = {(i,j) for i in range(1,n) for j in bits(rows[i]) if j}
    private, avoiding, liftable = set(), set(), set()
    for S in combinations(range(n),2):
        rem = full ^ sum(1 << i for i in S)
        p = (rem-1) & rem
        while p:
            q = rem ^ p
            cross = [(u,v) for u in bits(p) for v in bits(rows[u] & q)]
            assert cross
            if len(cross) == 1:
                e = cross[0]
                private.add(e)
                if 0 not in S:
                    avoiding.add(e)
                if 0 not in S or (p & pred).bit_count() <= 1 or (q & rows[0]).bit_count() <= 1:
                    liftable.add(e)
            p = (p-1) & rem
    print("order",n,"internal missing private / root-avoiding / liftable",
          [sorted(internal-x) for x in (private,avoiding,liftable)],flush=True)
    return internal-liftable

def join_audit(rows):
    m = len(rows)-1
    n = 2*m
    pred = tuple(i for i in range(1,m+1) if rows[i] & 1)
    succ = tuple(bits(rows[0]))
    interior = {(i,j) for i in range(1,m+1) for j in bits(rows[i]) if j}
    base = interior | {(v+m,u+m) for u,v in interior}
    sig = Counter()
    for f in permutations(pred):
        for g in permutations(succ):
            arcs = base | set(zip(pred,[u+m for u in f])) | set(zip([u+m for u in succ],g))
            out = [sum(1<<v for a,v in arcs if a==u) for u in range(n+1)]
            inc = [sum(1<<u for u,b in arcs if b==v) for v in range(n+1)]
            assert all((out[u].bit_count(),inc[u].bit_count()) in {(3,4),(4,3)}
                       for u in range(1,n+1))
            def reach(u,alive,rr,e=None):
                seen = todo = 1<<u
                while todo:
                    b = todo & -todo
                    todo ^= b
                    a = b.bit_length()-1
                    nbr = rr[a]
                    if e and a == e[0]:
                        nbr &= ~(1<<e[1])
                    new = nbr & alive & ~seen
                    seen |= new
                    todo |= new
                return seen
            missing = set(arcs)
            checks = 0
            for d in range(3):
                for S in combinations(range(1,n+1),d):
                    alive = ((1<<(n+1))-2) ^ sum(1<<u for u in S)
                    a = (alive & -alive).bit_length()-1
                    assert reach(a,alive,out) == reach(a,alive,inc) == alive
                    checks += 1
                    for e in tuple(missing):
                        u,v = e
                        if u not in S and v not in S and not (reach(u,alive,out,e)>>v & 1):
                            missing.remove(e)
            sig[tuple(sorted(missing))] += 1
    print("joined order",n,"arcs",len(arcs),"deletion sets",checks,
          "dispensable tuples and multiplicities",dict(sig),flush=True)

for adj in [
    [(1,2,3),(2,3,6),(1,3,5),(1,2,4),(0,3,5,6),(0,2,4,6),(0,1,4,5)],
    [(2,3,4),(2,3,4),(1,4,7),(1,4,6),(2,3,5),(1,2,3,8),(0,1,7,8),(0,5,6,8),(0,5,6,7)]
]:
    cap_audit(tuple(sum(1<<j for j in r) for r in adj))

V = range(9)
L = {(u,v): i+1 for i,(u,v) in enumerate(
     (u,v) for u in V for v in V if u!=v and not (u>=5 and 1<=v<=4))}
lr = [sum(1<<x for (u,v),x in L.items() if u==i) for i in V]
lc = [sum(1<<x for (u,v),x in L.items() if v==i) for i in V]
all_l = sum(1<<x for x in L.values())
cuts = []
for S in combinations(V,2):
    rem = 511 ^ sum(1<<u for u in S)
    p = (rem-1)&rem
    while p:
        q = rem^p
        cross = [(u,v) for u in bits(p) for v in bits(q)]
        h = sum(1<<(4*(u-5)+v-1) for u,v in cross if (u,v) not in L)
        l = sum(1<<L[e] for e in cross if e in L)
        extra = (0,)
        if 0 in S:
            a = sum(1<<L[u,0] for u in bits(p))
            b = sum(1<<L[0,v] for v in bits(q))
            extra = tuple({a^(1<<i) for i in bits(a)} | {b^(1<<i) for i in bits(b)})
        cuts.append((h,l,extra))
        p = (p-1)&rem

def minimal(masks):
    keep = []
    for m in sorted(masks,key=lambda x:(x.bit_count(),x)):
        if not any((k&m)==k for k in keep):
            keep.append(m)
    return keep

def triples_mod_symmetry(H):
    # Reversal exchanges the two four-vertex classes and transposes H.
    E = tuple(bits(H))
    triples = {sum(1<<e for e in t) for t in combinations(E,3)}
    actions = set()
    for a in permutations(range(4)):
        for b in permutations(range(4)):
            for tr in (False,True):
                T = tuple((4*b[e%4]+a[e//4] if tr else 4*a[e//4]+b[e%4]) for e in E)
                if sum(1<<j for j in T)==H:
                    actions.add(T)
    reps = []
    while triples:
        t = min(triples)
        orb = {sum(1<<j for e,j in zip(E,T) if t>>e&1) for T in actions}
        assert orb <= triples
        reps.append(t)
        triples -= orb
    return reps

def prepare(H):
    E = tuple(bits(H))
    heavy = {(5+e//4,1+e%4) for e in E}
    ds = ([(lr[i],3+(i>=5)-sum(u==i for u,v in heavy)) for i in V]
          + [(lc[i],3+(1<=i<=4)-sum(v==i for u,v in heavy)) for i in V])
    base = []
    for m,d in ds:
        xs = tuple(bits(m))
        assert 0<=d<=len(xs)
        base.extend(list(c) for c in combinations(xs,len(xs)-d+1))
        base.extend([-x for x in c] for c in combinations(xs,d+1))
    avail = {}
    def enough(m):
        if m not in avail:
            avail[m] = all((r & ~m).bit_count()>=d for r,d in ds)
        return avail[m]
    strong = set()
    opts = {e:set() for e in E}
    for h,l,extra in cuts:
        hit = H&h
        if hit & (hit-1) or not enough(l):
            continue
        if not hit:
            strong.add(l)
        else:
            opts[hit.bit_length()-1].update(l|x for x in extra if enough(l|x))
    base.extend(list(bits(m)) for m in minimal(strong))

    # Strengthen each witness using the exact degree+connectivity problem.
    # An impossible witness is removed. Every extra signed light literal
    # added to a witness must be forced under its original absent arcs.
    cnf = list(base)
    groups = {}
    top = max(L.values())
    needs = {}
    pmask = lambda model: sum(1<<x for x in model if x>0)
    with Solver(name="m22",bootstrap_with=base) as oracle:
        cache = {}
        for e in E:
            closures = {}
            for m in minimal(opts[e]):
                if m not in cache:
                    neg = [-i for i in bits(m)]
                    if not oracle.solve(assumptions=neg):
                        cache[m] = None
                    else:
                        ref = pmask(oracle.get_model())
                        undecided = all_l & ~m
                        on,off = 0,m
                        while undecided:
                            b = undecided & -undecided
                            i = b.bit_length()-1
                            flip = -i if ref & b else i
                            if oracle.solve(assumptions=neg+[flip]):
                                delta = ref ^ pmask(oracle.get_model())
                                assert delta & b
                                undecided &= ~delta
                            else:
                                if ref & b:
                                    on |= b
                                else:
                                    off |= b
                                undecided ^= b
                        cache[m] = (on,off)
                if cache[m] is not None:
                    on,off = cache[m]
                    closures[off] = (on,m)
            groups[e] = []
            for off in minimal(closures):
                on,orig = closures[off]
                top += 1
                w = top
                groups[e].append(w)
                needs[w] = (on,off,[-i for i in bits(orig)])
                cnf.extend([-w,i] for i in bits(on))
                cnf.extend([-w,-i] for i in bits(off))

        bad = {}
        for e in E:
            top += 1
            bad[e] = top
            xs = [top]+groups[e]
            cnf.append(xs)
            if len(xs)>1:
                enc = CardEnc.atmost(xs,1,top_id=top,encoding=EncType.seqcounter)
                cnf.extend(enc.clauses)
                top = enc.nv

        # Pairwise support clauses are redundant, but can rule out an
        # entire choice of bad triple without branching on any light arc.
        # Leaving a pair untested only weakens this acceleration.
        tested = 0
        cutoff = monotonic()+2.5
        for e,f in combinations(E,2):
            sf = {v:[] for v in groups[f]}
            for w in groups[e]:
                on,off,xs = needs[w]
                sw = []
                for v in groups[f]:
                    pon,poff,ys = needs[v]
                    ok = not ((on & poff) or (pon & off)) and enough(off|poff)
                    if ok and tested<18000 and monotonic()<cutoff:
                        tested += 1
                        ok = oracle.solve(assumptions=xs+ys)
                    if ok:
                        sw.append(v)
                        sf[v].append(w)
                    else:
                        cnf.append([-w,-v])
                if len(sw)<len(groups[f]) or not sw:
                    cnf.append([-w,bad[f]]+sw)
            for v,ws in sf.items():
                if len(ws)<len(groups[e]) or not ws:
                    cnf.append([-v,bad[e]]+ws)
    # Pad the allowed failures to exactly three; each triple is tested
    # under assumptions. This is equivalent to permitting at most three.
    forced = sum(1<<e for e in E if not groups[e])
    ts = [t for t in triples_mod_symmetry(H) if (t&forced)==forced]
    return Solver(name="g4",bootstrap_with=cnf),bad,ts,heavy

def pass_triples(job,budget,deadline):
    H,sol,bad,ts,heavy = job
    left = []
    for i,t in enumerate(ts):
        if monotonic()>=deadline:
            left.extend(ts[i:])
            break
        sol.conf_budget(budget)
        ans = sol.solve_limited(assumptions=[x if t>>e&1 else -x for e,x in bad.items()])
        if ans is None:
            left.append(t)
        elif ans:
            pos = set(sol.get_model())
            edges = heavy | {e for e,x in L.items() if x in pos}
            rows = tuple(sum(1<<v for a,v in edges if a==u) for u in V)
            print("SAT mask",H,"bad triple",t,"out-neighbors",
                  [tuple(bits(r)) for r in rows],flush=True)
            assert len(cap_audit(rows))<=3
            join_audit(rows)
            return True,[]
    return False,left

def main():
    start = monotonic()
    stop = start+277
    jobs = []
    closed = []
    for H in pending_masks:
        if monotonic()>stop-7:
            break
        sol,bad,ts,heavy = prepare(H)
        job = (H,sol,bad,ts,heavy)
        found,left = pass_triples(job,2500,min(stop,monotonic()+3))
        print("mask",H,"symmetry triples after forced exclusions",len(ts),
              "remaining",len(left),"elapsed",round(monotonic()-start,1),flush=True)
        if found:
            return
        if left:
            jobs.append((H,sol,bad,left,heavy))
        else:
            closed.append(H)
            sol.delete()
    for budget in (9000,35000,120000,350000):
        if not jobs or monotonic()>=stop:
            break
        next_jobs = []
        for i,job in enumerate(jobs):
            H,sol,bad,ts,heavy = job
            slot = max(0,(stop-monotonic())/max(1,len(jobs)-i))
            found,left = pass_triples(job,budget,min(stop,monotonic()+slot))
            if found:
                return
            if left:
                next_jobs.append((H,sol,bad,left,heavy))
            else:
                closed.append(H)
                sol.delete()
        jobs = next_jobs
    print("proved UNSAT for <=3 nonliftable heavy arcs:",sorted(closed),
          "remaining triple masks",{h:t for h,s,b,t,a in jobs},
          "unstarted",sorted(set(pending_masks)-set(closed)-{j[0] for j in jobs}),
          "seconds",round(monotonic()-start,2),flush=True)

main()
```
