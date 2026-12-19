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

masks = tuple(m for m in range(64) if not paths6(append(H,m),1))
gate = {m for m in masks if m and not paths6(append(append(H,m),64),1)}
reflection = tuple((4-i)%6 for i in range(6))
def reflect(m):
    return sum(1<<reflection[v] for v in bits(m))
gate_reps = {m for m in gate if m<=reflect(m)}

# Pair compatibility is exact on the hole plus two vertices. This includes
# forced edges as well as forbidden edges, independently of any game model.
pair = {}
for a,b in combinations_with_replacement(masks,2):
    vals = tuple(i for i in (0,1) if not paths6(append(append(H,a),b+64*i),1))
    pair[a,b] = pair[b,a] = vals
print("Gate labels / rooted reflection orbits:",len(gate),len(gate_reps),flush=True)

def experiment(n,h,seconds):
    deadline = monotonic()+seconds
    S = Solver(name="cadical195")
    E = {(a,b):i for i,(a,b) in enumerate(combinations(range(n),2),1)}
    counter = len(E)
    def var():
        nonlocal counter
        counter += 1
        return counter
    def e(v,w):
        return E[min(v,w),max(v,w)]
    fixed = {e(v,w):bool(H[v]&(1<<w)) for v,w in combinations(range(6),2)}
    for v in range(6):
        fixed[e(7,v)] = False
    fixed[e(6,7)] = True
    for x,val in fixed.items():
        S.add_clause([x if val else -x])
    def conj(terms):
        z = set()
        for x in terms:
            if abs(x) in fixed:
                if fixed[abs(x)]!=(x>0):
                    return None
            elif -x in z:
                return None
            else:
                z.add(x)
        return frozenset(z)
    def clause(L):
        z = conj(-x for x in L)
        if z is not None:
            S.add_clause([-x for x in z])
    domains = {v:tuple(sorted(gate_reps)) if v==6 else (0,) if v==7 else masks
               for v in range(6,n)}
    T = {}
    for v,domain in domains.items():
        for m in domain:
            x = T[v,m] = var()
            for u in range(6):
                clause([-x,e(u,v) if (m>>u)&1 else -e(u,v)])
        S.add_clause([T[v,m] for m in domain])
    for u,v in combinations(range(6,n),2):
        for a in domains[u]:
            for b in domains[v]:
                if u>=8 and v==u+1 and a>b:
                    S.add_clause([-T[u,a],-T[v,b]])
                else:
                    vals = pair[a,b]
                    if len(vals)<2:
                        clause([-T[u,a],-T[v,b]]+
                               ([e(u,v) if vals[0] else -e(u,v)] if vals else []))

    @lru_cache(120000)
    def guards(C,D):
        out = {conj(e(a,b) for a,b in zip(C,q) if a!=b) for q in set(permutations(D))}
        out.discard(None)
        return tuple(z for z in out if not any(w<z for w in out))

    def rel(D,r,t):
        # Four independent twins per vertex. A passing robber sharing a
        # fiber with a cop occupies a different copy. An arriving robber
        # can choose an unoccupied copy. No robber edge within a fiber.
        return conj(([e(r,t)] if r!=t else [])+[-e(t,v) for v in set(D) if t!=v])

    conjunctions = {}
    def indicator(z):
        if len(z)==1:
            return next(iter(z))
        if z not in conjunctions:
            x = conjunctions[z] = var()
            for a in z:
                S.add_clause([-x,a])
        return conjunctions[z]

    # Reuse a tail obligation even when different cop triples can move
    # onto F: whether F covers N[r] depends on F and r, not its origin.
    covered = {}
    def escape(F,r):
        key = F,r
        if key not in covered:
            zs = {rel(F,r,t) for t in range(n)}
            zs.discard(None)
            if frozenset() in zs:
                covered[key] = True
            elif not zs:
                covered[key] = False
            else:
                x = var()
                S.add_clause([-x]+[indicator(z) for z in zs])
                covered[key] = x
        return covered[key]
    states = {}
    def mid(D,r):
        key = D,r
        if key not in states:
            z = rel(D,5,r)
            if z is None:
                return None
            x = states[key] = var()
            for a in z:
                S.add_clause([-x,a])
        return states[key]
    rootcuts,tailcuts = set(),set()
    def rootcut(D):
        if D in rootcuts:
            return
        rootcuts.add(D)
        if h==2:
            y = escape(D,5)
            if y is True:
                return
            xs = [] if y is False else [y]
        else:
            xs = [x for t in range(n) if (x:=mid(D,t)) is not None]
        for z in guards(ROOT,D):
            S.add_clause([-a for a in z]+xs)
    def tailcut(D,r,F):
        if (D,r,F) in tailcuts:
            return
        tailcuts.add((D,r,F))
        y = escape(F,r)
        if y is True:
            return
        x = mid(D,r)
        for z in guards(D,F):
            S.add_clause([-x]+[-a for a in z]+([] if y is False else [y]))

    for D in combinations_with_replacement(range(6),3):
        if guards(ROOT,D):
            rootcut(D)
    models = cuts = 0
    try:
        while monotonic()<deadline:
            S.conf_budget(1800)
            res = S.solve_limited()
            if res is None:
                continue
            if not res:
                return "UNSAT",models,cuts,len(rootcuts),len(tailcuts),None
            models += 1
            yes = {x for x in S.get_model() if x>0}
            a = [0]*n
            for (u,v),x in E.items():
                if x in yes:
                    a[u] |= 1<<v
                    a[v] |= 1<<u
            g = tuple(a)
            bad = paths6(g,160)
            for p in bad:
                clause([-e(p[a],p[b]) if b==a+1 else e(p[a],p[b])
                        for a,b in combinations(range(6),2)])
            cuts += len(bad)
            N = tuple(a|(1<<i) for i,a in enumerate(g))
            def replies(D,r):
                return N[r] & ~(g[D[0]] | g[D[1]] | g[D[2]])
            @lru_cache(None)
            def moves(C):
                return tuple(sorted({tuple(sorted(q)) for q in product(*(tuple(bits(N[v])) for v in C))}))
            @lru_cache(None)
            def closing(C,r):
                return next((F for F in moves(C) if not replies(F,r)),None)
            failures = 0
            for D in moves(ROOT):
                rr = replies(D,5)
                if h==2:
                    if not rr:
                        rootcut(D)
                        failures += 1
                else:
                    fail = {}
                    for t in bits(rr):
                        F = closing(D,t)
                        if F is None:
                            break
                        fail[t] = F
                    else:
                        failures += 1
                        rootcut(D)
                        for t,F in fail.items():
                            tailcut(D,t,F)
            moves.cache_clear()
            closing.cache_clear()
            if not failures and not bad:
                s = 1
                while True:
                    a = s
                    for v in bits(s):
                        a |= g[v]
                    if s==a:
                        break
                    s = a
                k = tuple(sum(1<<j for j,w in enumerate(bits(s)) if g[v]&(1<<w)) for v in bits(s))
                return "SAT",models,cuts,len(rootcuts),len(tailcuts),k
        return "UNKNOWN",models,cuts,len(rootcuts),len(tailcuts),None
    finally:
        guards.cache_clear()
        S.delete()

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
        L = []
        for i,s in enumerate(W):
            for d in M[i]:
                s &= Z[d]
                if not s:
                    break
            L.append(s)
        if L==W:
            return ranks,(len(P),sum(s.bit_count() for s in W),min(s.bit_count() for s in W))
        W = L
        h += 1

end = monotonic()+224
for h,ns in ((2,range(8,15)), (3,(16,17,18,19,20))):
    for n in ns:
        if monotonic()>end:
            break
        st,md,pc,rc,tc,g = experiment(n,h,min(60,end-monotonic()))
        print("ALL rooted nondominating cycles: survival horizon, template order, result:",
              h,n,st,"models/P6 cuts/first/tail",md,pc,rc,tc,flush=True)
        if g is not None:
            assert not paths6(g,1)
            print("C6 then earlier-neighbor masks",tuple(g[v]&((1<<v)-1) for v in range(6,len(g))),flush=True)
            for twins in (True,False):
                for c in (3,2,1):
                    print(" copies/cops",4 if twins else 1,c,fixed(g,c,twins),flush=True)
            break
```
