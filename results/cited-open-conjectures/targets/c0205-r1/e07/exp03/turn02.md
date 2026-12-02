```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

V = tuple(range(21))
X, Y = V[:9], V[9:18]
ALL = (1 << 21) - 1
def mask(vs):
    return sum(1 << v for v in vs)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b
deletions = [mask(s) for k in range(3) for s in combinations(V,k)]

def reach(adj, root, alive):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        new = adj[b.bit_length()-1] & alive & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def experiment(pi):
    gx = [(18+i,3*i+j) for i in range(3) for j in range(3)]
    yg = [(9+3*i+j,18+i) for i in range(3) for j in range(3)]
    yx = [(9+3*i,3*pi[i]) for i in range(3)]
    H = gx + yg + yx
    P = set(H) | {(3*i+1,18+(i+1)%3) for i in range(3)} | {
        (18+i,10+3*((i+1)%3)) for i in range(3)}
    internal = [(a,b) for B in (X,Y) for a in B for b in B if a != b]
    p = {e:i+1 for i,e in enumerate(internal)}
    nvar = len(p)
    F = []
    def var():
        nonlocal nvar
        nvar += 1
        return nvar
    def exact(lits,k):
        assert 0 <= k <= len(lits)
        F.extend([-v for v in s] for s in combinations(lits,k+1))
        F.extend(list(s) for s in combinations(lits,len(lits)-k+1))
    for v in V:
        exact([p[a,b] for a,b in internal if a==v],
              (3 if v in X else 4)-sum(a==v for a,b in P))
        exact([p[a,b] for a,b in internal if b==v],
              (3 if v in Y else 4)-sum(b==v for a,b in P))

    # A heavy witness cannot have both L meeting X and R meeting Y:
    # the out-boundary of L intersect X and in-boundary of R intersect Y
    # would need 6 neighbors in total, but S and the gateways supply <=5.
    # For g_i -> x_ij, if L misses X, its two X siblings exhaust S.
    # Then g_i -> y_(i+1),1 -> g_(i+1) -> x_(i+1),0 reaches R.
    # Hence R misses Y, and misses G since each gateway has 3 Y parents.
    # Reverse this for Y -> G. For Y -> X, either R is pure X or L
    # is pure Y (each gateway has 3 X children as well as 3 Y parents).
    # Thus enumerating pure sides suffices; no disjoint-fragment axiom.
    opts = {e:[] for e in H}
    for B,reverse in [(X,False),(Y,True)]:
        def orient(e):
            return e[::-1] if reverse else e
        OP = {orient(e) for e in P}
        op = {orient(e):p[e] for e in internal if e[0] in B}
        row = {v:3-int((v%3)==1) for v in B}
        col = {v:3-int((v%3)==0) for v in B}
        for size in range(1,10):
            for q in combinations(B,size):
                Q = set(q)
                outside = sorted(set(B)-Q)
                # Necessary local connectivity cuts, in both directions.
                for transpose in [False,True]:
                    fixed = {a for a,b in OP if b in Q} if transpose else {
                        b for a,b in OP if a in Q}
                    if len(fixed) <= 2:
                        for c in combinations(outside,min(len(outside),2-len(fixed))):
                            T = set(outside)-set(c)
                            F.append([v for (a,b),v in op.items() if
                                      (a in T and b in Q if transpose else a in Q and b in T)])
                for e in H:
                    u,v = orient(e)
                    if v not in Q or u in B:
                        continue
                    forced = {a for a,b in OP-{(u,v)} if b in Q}
                    if u in forced or len(forced)>2:
                        continue
                    for c in combinations(outside,min(len(outside),2-len(forced))):
                        Lb = set(outside)-set(c)
                        forb = {ij for ij in op if ij[0] in Lb and ij[1] in Q}
                        if any(8-sum(a==t for a,b in forb)<row[t] or
                               8-sum(b==t for a,b in forb)<col[t] for t in B):
                            continue
                        w = var()
                        F.extend([-w,-op[ij]] for ij in sorted(forb))
                        opts[e].append(w)
    active = {e:var() for e in H}
    F.extend([-active[e],*opts[e]] for e in H)
    print("pi",pi,"single-cut option counts", [len(opts[e]) for e in H],flush=True)

    def verify(A):
        out = [0]*21
        inc = [0]*21
        for a,b in A:
            out[a] |= 1<<b
            inc[b] |= 1<<a
        assert [m.bit_count() for m in out] == [3]*9+[4]*12
        assert [m.bit_count() for m in inc] == [4]*9+[3]*9+[4]*3
        failed = set()
        passed = [0]*3
        for s in deletions:
            alive = ALL ^ s
            root = (alive & -alive).bit_length()-1
            f,r = reach(out,root,alive),reach(inc,root,alive)
            if f == r == alive:
                passed[s.bit_count()] += 1
            for L,R in ((f,alive^f),(alive^r,r)):
                if not L or not R:
                    continue
                assert not any((L>>a)&(R>>b)&1 for a,b in P)
                failed.add(tuple(p[a,b] for a,b in internal if (L>>a)&(R>>b)&1))
        if failed:
            return failed,None
        cuts = []
        for i,(u,v) in enumerate(H):
            out[u] ^= 1<<v
            for s in deletions:
                if s.bit_count()!=2 or (s & ((1<<u)|(1<<v))):
                    continue
                L = reach(out,u,ALL^s)
                if not (L>>v)&1:
                    R = ALL ^ (s|L)
                    assert [(a,b) for a,b in A if (L>>a)&(R>>b)&1] == [(u,v)]
                    cuts.append((i,tuple(bits(s)),L))
                    break
            out[u] ^= 1<<v
        mats = [[(out[v]>>B[0])&511 for v in B] for B in (X,Y)]
        return failed,(mats,passed,cuts)

    lo,hi = 0,sum(bool(opts[e]) for e in H)
    best = None
    refinements = 0
    deadline = monotonic()+57
    with ITotalizer(lits=[-active[e] for e in H],ubound=21,top_id=nvar) as t:
        with Minisat22(bootstrap_with=F+t.cnf.clauses) as solver:
            while lo<hi and monotonic()<deadline:
                target = (lo+hi+1)//2
                solver.conf_budget(3000)
                sat = solver.solve_limited(assumptions=[-t.rhs[21-target]])
                if sat is None:
                    continue
                if not sat:
                    hi = target-1
                    continue
                model = set(solver.get_model())
                A = P | {e for e,v in p.items() if v in model}
                failures,cert = verify(A)
                if failures:
                    for clause in sorted(failures):
                        solver.add_clause(list(clause))
                    refinements += len(failures)
                    continue
                mats,passed,cuts = cert
                assert len(cuts)>=target and passed==[1,21,210]
                assert {i for i,e in enumerate(H) if active[e] in model} <= {
                    i for i,s,L in cuts}
                lo,best = len(cuts),cert
                assert lo<=hi
    print("pi",pi,"simultaneous maximum interval",(lo,hi),"lazy clauses",refinements,
          "best (X,Y row masks; pass counts; heavy index, separator, L mask)",best,
          flush=True)

for pi in [(0,1,2),(1,0,2),(1,2,0),(2,0,1)]:
    experiment(pi)
```
