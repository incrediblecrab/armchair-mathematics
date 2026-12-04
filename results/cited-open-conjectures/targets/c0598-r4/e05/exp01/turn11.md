```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

H = tuple((1 << ((v-1)%6)) | (1 << ((v+1)%6)) for v in range(6))
ROOT = (1,2,3)
OPEN = ((0,2,4),(0,1,2),(2,3,4))
def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def paths6(g,limit):
    found = []
    def walk(v,p,f):
        if len(p)==6:
            if p[0]<v:
                found.append(p)
            return
        for w in bits(f & g[v]):
            walk(w,p+(w,),f & ~(g[v] | (1<<v)))
            if len(found)>=limit:
                break
    for v in range(len(g)):
        walk(v,(v,),((1<<len(g))-1) ^ (1<<v))
        if len(found)>=limit:
            break
    return found

def component(g):
    s = 1
    while True:
        t = s
        for v in bits(s):
            t |= g[v]
        if t==s:
            return tuple(sum(1<<j for j,w in enumerate(bits(s)) if (g[v]>>w)&1)
                         for v in bits(s))
        s = t

# Search on templates blown up by four independent twins at EVERY vertex.
# P6-freeness is unchanged: no two vertices of a P6 are false twins.
# Safe states in a cop's fiber use a different copy. With <=3 cops an
# arriving robber can always choose such a copy, and a passing robber keeps
# its safe copy. Thus the quotient below is exact, not a heuristic.
def search(sig,n,seconds):
    end = monotonic()+seconds
    base = H
    for m in sig:
        base = append(base,m)
    k = len(base)
    solver = Solver(name="cadical195")
    E = {(a,b):j for j,(a,b) in enumerate(combinations(range(n),2),1)}
    serial = len(E)
    def var():
        nonlocal serial
        serial += 1
        return serial
    def e(v,w):
        return E[min(v,w),max(v,w)]
    fixed = {e(v,w):bool((base[v]>>w)&1) for v,w in combinations(range(k),2)}
    for x,val in fixed.items():
        solver.add_clause([x if val else -x])
    def reduce_lits(lits):
        z = set()
        for x in lits:
            if abs(x) in fixed:
                if fixed[abs(x)]!=(x>0):
                    return None
            elif -x in z:
                return None
            else:
                z.add(x)
        return frozenset(z)
    def clause(L):
        neg = reduce_lits(-x for x in L)
        if neg is not None:
            solver.add_clause([-x for x in sorted(neg)])
    for a in range(k,n-1):
        for j in range(6):
            for p in range(1<<(5-j)):
                clause([-e(j,a),e(j,a+1)]+
                       [(-e(h,v) if (p>>(h-j-1))&1 else e(h,v))
                        for h in range(j+1,6) for v in (a,a+1)])

    # A reply fiber t is usable from r after move D if reached by a pass
    # or edge, and it has no edge to any member of D. Equality t in D is
    # permitted precisely because this is the four-copy construction.
    def reply_terms(D,r,t):
        return reduce_lits(([e(r,t)] if r!=t else [])+[-e(t,v) for v in set(D) if t!=v])
    terms = {}
    def indicator(z):
        if len(z)==1:
            return next(iter(z))
        if z not in terms:
            x = terms[z] = var()
            for a in z:
                solver.add_clause([-x,a])
        return terms[z]
    states = {}
    def middle(D,t):
        key = D,t
        if key not in states:
            z = reply_terms(D,5,t)
            if z is None:
                return None
            x = states[key] = var()
            for a in z:
                solver.add_clause([-x,a])
        return states[key]

    @lru_cache(120000)
    def guards(C,D):
        out = {reduce_lits(e(a,b) for a,b in zip(C,q) if a!=b)
               for q in set(permutations(D))}
        out.discard(None)
        return tuple(sorted((z for z in out if not any(w<z for w in out)),key=lambda z:tuple(sorted(z))))

    rootcuts, tailcuts = set(),set()
    def rootcut(D):
        if D in rootcuts:
            return
        rootcuts.add(D)
        xs = [x for t in range(n) if (x:=middle(D,t)) is not None]
        for z in guards(ROOT,D):
            solver.add_clause([-a for a in z]+xs)
    def tailcut(C,r,D):
        key = C,r,D
        if key in tailcuts:
            return
        tailcuts.add(key)
        x = middle(C,r)
        if x is None:
            return
        zs = set(reply_terms(D,r,t) for t in range(n))
        zs.discard(None)
        if frozenset() in zs:
            return
        xs = [indicator(z) for z in sorted(zs,key=lambda z:tuple(sorted(z)))]
        for guard in guards(C,D):
            solver.add_clause([-x]+[-a for a in guard]+xs)

    rounds = pcuts = 0
    try:
        while monotonic()<end:
            solver.conf_budget(1800)
            sat = solver.solve_limited()
            if sat is None:
                continue
            if not sat:
                return "UNSAT",rounds,pcuts,len(rootcuts),len(tailcuts),None
            rounds += 1
            yes = {x for x in solver.get_model() if x>0}
            a = [0]*n
            for (u,v),x in E.items():
                if x in yes:
                    a[u] |= 1<<v
                    a[v] |= 1<<u
            g = tuple(a)
            bad = paths6(g,100)
            for p in bad:
                clause([-e(p[a],p[b]) if b==a+1 else e(p[a],p[b])
                        for a,b in combinations(range(6),2)])
            pcuts += len(bad)
            N = tuple(a|(1<<i) for i,a in enumerate(g))
            def replies(D,r):
                return N[r] & ~(g[D[0]] | g[D[1]] | g[D[2]])
            @lru_cache(None)
            def moves(C):
                return tuple(sorted({tuple(sorted(q)) for q in
                                     product(*(tuple(bits(N[v])) for v in C))}))
            # Refine only when a first move ACTUALLY wins by turn three in
            # this model. Each legal second move used in the refinement is
            # guarded separately; it need not stay legal in the next model.
            failed = 0
            for D in moves(ROOT):
                fail = {}
                for t in bits(replies(D,5)):
                    F = next((q for q in moves(D) if not replies(q,t)),None)
                    if F is None:
                        break
                    fail[t] = F
                else:
                    failed += 1
                    rootcut(D)
                    for t,F in fail.items():
                        tailcut(D,t,F)
            moves.cache_clear()
            if not failed and not bad:
                return "SAT",rounds,pcuts,len(rootcuts),len(tailcuts),component(g)
        return "UNKNOWN",rounds,pcuts,len(rootcuts),len(tailcuts),None
    finally:
        guards.cache_clear()
        solver.delete()

def fixed(g,c,twins):
    n = len(g)
    N = tuple(a | (1<<v) for v,a in enumerate(g))
    A = g if twins else N
    P = tuple(combinations_with_replacement(range(n),c))
    ix = {C:i for i,C in enumerate(P)}
    M,W = [],[]
    for C in P:
        d = 0
        for v in C:
            d |= A[v]
        W.append(((1<<n)-1)&~d)
        M.append(tuple({ix[tuple(sorted(q))] for q in product(*(tuple(bits(N[v])) for v in C))}))
    h = 1
    ranks = [None]*4
    while True:
        near = {}
        for s in set(W):
            a = 0
            for t in bits(s):
                a |= N[t]
            near[s] = a
        Z = [near[s] for s in W]
        if c==3:
            if ranks[0] is None and not W[ix[ROOT]]&32:
                ranks[0] = h
            for j,D in enumerate(OPEN,1):
                if ranks[j] is None and not Z[ix[D]]&32:
                    ranks[j] = h+1
        T = []
        for i,s in enumerate(W):
            for d in M[i]:
                s &= Z[d]
                if not s:
                    break
            T.append(s)
        if T==W:
            return ranks,(len(P),sum(s.bit_count() for s in W),min(s.bit_count() for s in W))
        W = T
        h += 1

seeds = ((42,64),(9,64),(42,64,34,36,164,40),(9,64,98,164,100,40))
deadline = monotonic()+208
for n in (12,14,16,19,22,26):
    hit = False
    for sig in seeds:
        if monotonic()>deadline:
            break
        status,models,pcuts,rc,tc,g = search(sig,n,min(15,deadline-monotonic()))
        print("Survive unrestricted turn THREE: core",sig,"template order",n,status,
              "models / path cuts / opening obligations / follow-up obligations",
              models,pcuts,rc,tc,flush=True)
        if g is not None:
            assert not paths6(g,1)
            print("Connected template: C6 then earlier-neighbor masks",
                  tuple(g[i]&((1<<i)-1) for i in range(6,len(g))),flush=True)
            for twins in (True,False):
                for c in (3,2,1):
                    ranks,stat = fixed(g,c,twins)
                    print("  copies",4 if twins else 1,"cops",c,"root/pincer/L/R",ranks,
                          "quotient placements / surviving states / minimum",stat,flush=True)
                    if twins and c==3:
                        assert ranks[0] is None or ranks[0]>=4
            hit = True
            break
    if hit or monotonic()>deadline:
        break
```
