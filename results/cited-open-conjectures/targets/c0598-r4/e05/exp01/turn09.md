```python
from itertools import combinations, combinations_with_replacement, permutations, product
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

H = tuple((1 << ((v-1)%6)) | (1 << ((v+1)%6)) for v in range(6))
C = (1,2,3)
first = ((0,2,4),(0,1,2),(2,3,4))

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def paths6(g, limit):
    out = []
    def walk(p,f):
        if len(p)==6:
            if p[0]<p[-1]:
                out.append(p)
            return
        v = p[-1]
        for w in bits(f & g[v]):
            walk(p+(w,),f & ~(g[v] | (1<<v)))
            if len(out)>=limit:
                break
    for v in range(len(g)):
        walk((v,),((1<<len(g))-1) ^ (1<<v))
        if len(out)>=limit:
            break
    return out

# A sharp local test: can the robber survive the SECOND unrestricted cop
# turn? A witness needs only the labeled eight vertices and neighbors of 5:
# deleting all other vertices removes cop moves but removes no first reply.
# This reduction is used for turn two only, never for later horizons.
def search(n, gate, seconds):
    end = monotonic()+seconds
    base = append(append(H,gate),64)
    S = Solver(name="cadical195")
    E = {(a,b):i for i,(a,b) in enumerate(combinations(range(n),2),1)}
    def e(a,b):
        return E[min(a,b),max(a,b)]
    serial = len(E)
    fixed = {}
    def pin(a,b,value):
        x = e(a,b)
        fixed[x] = bool(value)
        S.add_clause([x if value else -x])
    for a,b in combinations(range(8),2):
        pin(a,b,(base[a]>>b)&1)
    for v in range(8,n):
        pin(5,v,True)
    def clause(L):
        buf = set()
        for x in L:
            v = fixed.get(abs(x))
            if v is not None:
                if v==(x>0):
                    return
            elif -x in buf:
                return
            else:
                buf.add(x)
        S.add_clause(sorted(buf))
    # Order free vertices by their cycle mask. Preclude every forbidden
    # one-vertex extension of the FULL eight-vertex core immediately.
    bad = [m for m in range(256) if m&32 and paths6(append(base,m),1)]
    for v in range(8,n):
        for m in bad:
            clause([-e(i,v) if (m>>i)&1 else e(i,v) for i in range(8)])
    for a in range(8,n-1):
        for j in range(5):
            for p in range(1<<(4-j)):
                clause([-e(j,a),e(j,a+1)] +
                       [(-e(h,v) if (p>>(h-j-1))&1 else e(h,v))
                        for h in range(j+1,5) for v in (a,a+1)])
    covered = set()
    def require_reply(D):
        nonlocal serial
        if D in covered:
            return
        covered.add(D)
        guards = []
        for q in set(permutations(D)):
            g = {e(v,w) for v,w in zip(C,q) if v!=w}
            if not any(fixed.get(x) is False for x in g):
                guards.append(frozenset(x for x in g if x not in fixed))
        guards = set(guards)
        if not guards:
            return
        witnesses = []
        for r in range(n):
            if r in D:
                continue
            literals = (set() if r==5 else {e(5,r)}) | {-e(r,v) for v in D}
            if any(fixed.get(abs(x))==(x<0) for x in literals):
                continue
            free = {x for x in literals if abs(x) not in fixed}
            if not free:
                return
            if len(free)==1:
                witnesses.extend(free)
            else:
                serial += 1
                y = serial
                witnesses.append(y)
                for x in free:
                    S.add_clause([-y,x])
        for g in guards:
            if not any(h<g for h in guards):
                clause([-x for x in g]+witnesses)
    for D in combinations_with_replacement(range(8),3):
        require_reply(D)
    models = cuts = 0
    try:
        while monotonic()<end:
            S.conf_budget(1600)
            sat = S.solve_limited()
            if sat is None:
                continue
            if not sat:
                return "UNSAT",models,cuts,len(covered),None
            yes = {v for v in S.get_model() if v>0}
            g = [0]*n
            for (a,b),x in E.items():
                if x in yes:
                    g[a] |= 1<<b
                    g[b] |= 1<<a
            models += 1
            ps = paths6(g,150)
            for p in ps:
                clause([-e(p[a],p[b]) if b==a+1 else e(p[a],p[b])
                        for a,b in combinations(range(6),2)])
            cuts += len(ps)
            N = [a|(1<<v) for v,a in enumerate(g)]
            missing = {tuple(sorted((a,b,c))) for a,b,c in product(*(tuple(bits(N[v])) for v in C))
                       if not N[5] & ~(N[a]|N[b]|N[c])}
            assert not (missing & covered)
            for D in sorted(missing):
                require_reply(D)
            if not missing and not ps:
                return "SAT",models,cuts,len(covered),tuple(g)
        return "UNKNOWN",models,cuts,len(covered),None
    finally:
        S.delete()

def fixedpoint(g,k,confined=False):
    n = len(g)
    f = 6 if confined else n
    N = [a|(1<<v) for v,a in enumerate(g)]
    P = tuple(combinations_with_replacement(range(f),k))
    ix = {t:i for i,t in enumerate(P)}
    M,W = [],[]
    for t in P:
        d = 0
        for v in t:
            d |= N[v]
        W.append(((1<<n)-1)&~d)
        M.append(tuple({ix[tuple(sorted(q))] for q in product(
            *(tuple(bits(N[v]&((1<<f)-1))) for v in t))}))
    ranks = [None]*4
    h = 1
    while True:
        memo = {0:0}
        for s in set(W)-{0}:
            a = 0
            for r in bits(s):
                a |= N[r]
            memo[s] = a
        near = [memo[s] for s in W]
        if k==3:
            if ranks[0] is None and not W[ix[C]] & 32:
                ranks[0] = h
            for j,D in enumerate(first,1):
                if ranks[j] is None and not near[ix[D]] & 32:
                    ranks[j] = h+1
        new = []
        for i,s in enumerate(W):
            for j in M[i]:
                s &= near[j]
                if not s:
                    break
            new.append(s)
        if W==new:
            return ranks, (len(P),sum(s.bit_count() for s in W),min(s.bit_count() for s in W))
        W = new
        h += 1

for gate in (42,9):
    stop = monotonic()+99
    for n in range(8,30):
        if monotonic()>=stop:
            break
        status,models,cuts,ds,g = search(n,gate,min(17,stop-monotonic()))
        print("Survival through unrestricted turn two | gate, order, result, models, P6 cuts, cop triples:",
              gate,n,status,models,cuts,ds,flush=True)
        if g is not None:
            assert not paths6(g,1)
            print("C6 then earlier-neighbor masks:",tuple(g[v]&((1<<v)-1) for v in range(6,n)),flush=True)
            for k,confined in ((3,True),(3,False),(2,False),(1,False)):
                print(" k,confined, [root,pincer,left,right] capture turns, [placements,fixed states,min]:",
                      k,confined,fixedpoint(g,k,confined),flush=True)
            break
```
