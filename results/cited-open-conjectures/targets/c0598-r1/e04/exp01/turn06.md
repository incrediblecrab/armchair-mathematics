```python
import itertools as I
import functools, time
from collections import defaultdict, Counter
from pysat.solvers import Solver

# Project a putative host onto neighborhood types over its induced seed H.
# A winning host may be blown up into arbitrarily many true twins per vertex:
# this preserves P7-freeness, and a robber can lift her original strategy by
# projecting every cop onto its original vertex. Thus every reply, including
# a pass, can be represented by an adjacent fresh twin outside H.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(it):
    return sum(1 << v for v in set(it))

def adjcode(G, vs):
    return sum(((G[v] >> w) & 1) << j
               for j,(v,w) in enumerate(I.combinations(vs,2)))

def path_tables():
    one, two = defaultdict(set), defaultdict(set)
    for p in I.permutations(range(7)):
        if p[0] > p[-1]:
            continue
        g = [0]*7
        for a,b in zip(p,p[1:]):
            g[a] |= 1<<b
            g[b] |= 1<<a
        one[adjcode(g,range(6))].add(g[6])
        two[adjcode(g,range(5))].add((g[5]&31,g[6]&31,(g[5]>>6)&1))
    return one,two

ONE,TWO = path_tables()
def seed(m):
    g = [0]*10
    def edge(a,b):
        g[a] |= 1<<b
        g[b] |= 1<<a
    for v in range(5): edge(v,v+1)
    for v in range(4): edge(v,6+v); edge(5,6+v)
    for j,(a,b) in enumerate(I.combinations(range(6,10),2)):
        if m>>j&1: edge(a,b)
    K = (0,1,2,3)
    return g,[(K,5)]+[(tuple(v for v in K if v!=i)+(4,),6+i) for i in K]

def cols(M,n):
    return [mask(i for i,m in enumerate(M) if m>>v&1) for v in range(n)]

def parts(col,vs,allm):
    ls = [allm]
    for v in vs:
        ls = [x & ~col[v] for x in ls] + [x & col[v] for x in ls]
    return ls

def one_masks(g):
    n = len(g)
    col = cols(range(1<<n),n)
    live = (1 << (1<<n))-1
    for vs in I.combinations(range(n),6):
        bad = ONE.get(adjcode(g,vs))
        if bad:
            ps = parts(col,vs,live)
            for x in bad: live &= ~ps[x]
    return list(bits(live))

def pair_types(g,M):
    n = len(g)
    col = cols(M,n)
    allm = (1<<len(M))-1
    E = [[allm]*len(M) for _ in range(2)]
    for vs in I.combinations(range(n),5):
        bad = TWO.get(adjcode(g,vs))
        if not bad: continue
        ps = parts(col,vs,allm)
        restrictions = defaultdict(int)
        for i,j,e in bad:
            if ps[i] and ps[j]:
                restrictions[i,e] |= ps[j]
        for (i,e),v in restrictions.items():
            row,allowed = E[e], ~v
            for t in bits(ps[i]):
                row[t] &= allowed
    return col,E

def abstract(g,R,m):
    M = one_masks(g)
    col,E = pair_types(g,M)
    allm = (1<<len(M))-1
    n = len(g)
    N = [a|(1<<i) for i,a in enumerate(g)]
    Q = list(I.combinations_with_replacement(range(n),4))
    ids = {c:j for j,c in enumerate(Q)}
    @functools.lru_cache(None)
    def dest(j):
        return sorted({ids[tuple(sorted(d))] for d in I.product(*(bits(N[v]) for v in Q[j]))})
    safe = [allm & ~(col[a]|col[b]|col[c]|col[d]) for a,b,c,d in Q]
    # Given an upper bound on the common pool of available types, calculate
    # the full robber fixed point for cops restricted to moves inside H.
    def solve(pool):
        S = [v & pool for v in safe]
        rounds = 0
        while True:
            @functools.lru_cache(None)
            def pre(s):
                x = 0
                for t in bits(s):
                    x |= E[1][t]
                return x
            post = [pre(v) for v in S]
            L = []
            for j,s in enumerate(S):
                t = s
                for d in dest(j):
                    t &= post[d]
                    if not t: break
                L.append(t)
            if L == S: return S,rounds
            S = L
            rounds += 1
    obligations = {(d,r) for c,r in R for d in dest(ids[c])}
    pool = allm
    incompat = [allm & ~(a|b) for a,b in zip(*E)]
    for t,inc in enumerate(incompat):
        assert not (inc>>t&1)
        assert all(incompat[u]>>t&1 for u in bits(inc))
        assert E[1][t]>>t&1  # adjacent true twins
    conf = [[-1-t,-1-u] for t,v in enumerate(incompat) for u in bits(v) if t<u]
    phases = []
    while True:
        S,rd = solve(pool)
        cls = {S[d] & col[r] for d,r in obligations}
        if 0 in cls:
            print(m,'CLOSED: type fixed point',len(M),phases,rd,flush=True)
            return
        minimal = []
        for v in sorted(cls,key=int.bit_count):
            if all(w & ~v for w in minimal):
                minimal.append(v)
        with Solver(name='g4', bootstrap_with=conf) as sat:
            for v in minimal: sat.add_clause([1+t for t in bits(v)])
            if not sat.solve():
                print(m,'CLOSED: incompatible obligations',len(M),phases,rd,len(minimal),flush=True)
                return
            new = mask(t for t in bits(pool) if sat.solve(assumptions=[1+t]))
        phases.append((pool.bit_count(),rd,len(minimal),new.bit_count()))
        if new==pool: break
        pool=new

    # Refine the SAT relaxation with conditional winning-state constraints.
    # Each active type need not win everywhere; W(j,t) denotes an actual
    # winning reply projected onto t. Force all cop moves, but lazily.
    # An exhaustive UNSAT certifies closure; a SAT model certifies nothing
    # about the existence of a single realizing host.
    start=time.monotonic()
    varmap={}
    states=[]
    nxt=len(M)+1
    with Solver(name='g4',bootstrap_with=conf) as sat:
        def win(j,t):
            nonlocal nxt
            key=(j,t)
            if key not in varmap:
                varmap[key]=nxt
                states.append((j,t,nxt))
                sat.add_clause([-nxt,1+t])
                nxt+=1
            return varmap[key]
        for d,r in sorted(obligations):
            sat.add_clause([win(d,t) for t in bits(S[d]&col[r])])
        for t in bits(allm&~pool): sat.add_clause([-1-t])
        # Return one losing cop move per activated state per pass.
        loops=ncuts=0
        while time.monotonic()-start<27:
            if not sat.solve():
                print(m,'CLOSED: co-realizable type game UNSAT',len(M),phases,
                      'iterations/cuts/vars',loops,ncuts,len(states),flush=True)
                return
            model=sat.get_model()
            yes={x for x in model if x>0}
            act=defaultdict(int)
            chosen=[(j,t,v) for j,t,v in states if v in yes]
            for j,t,v in chosen: act[j] |= 1<<t
            if not loops:
                print(m,'types/incompatible pairs/propagation/initial vars',len(M),len(conf),phases,len(states),flush=True)
            cuts=0
            for j,t,v in chosen:
                cand=[d for d in dest(j) if not E[1][t]&act[d]]
                if not cand: continue
                d=min(cand,key=lambda d:(E[1][t]&S[d]).bit_count())
                sat.add_clause([-v]+[win(d,u) for u in bits(E[1][t]&S[d])])
                cuts+=1
            loops+=1
            ncuts+=cuts
            if not cuts:
                print(m,'UNRESOLVED: projected strategy SAT',len(chosen),
                      'active states;',loops,ncuts,len(states),flush=True)
                return
        print(m,'UNRESOLVED: lazy SAT budget',loops,ncuts,len(states),flush=True)

for m in [0,31,55,62,63]:
    abstract(*seed(m),m)
```
