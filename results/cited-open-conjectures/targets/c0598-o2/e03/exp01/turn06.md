```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import Counter
from math import comb
from time import monotonic
import random
import numpy as np
from pysat.solvers import Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def expand(x,B):
    y = 0
    for v in bits(x):
        y |= B[v]
    return y

def paths6(A):
    def dfs(p,avail):
        if len(p)==6:
            if p[0]<p[-1]:
                yield p
            return
        row = A[p[-1]]
        for w in bits(avail & row):
            yield from dfs(p+(w,),avail & ~row)
    for v in range(len(A)):
        yield from dfs((v,),((1<<len(A))-1) ^ (1<<v))

def local(t):
    es = [(u,v) for v in range(6,6+t) for u in range(6)] + ([(6,7)] if t==2 else [])
    rules = set()
    for P in permutations(range(6+t),6):
        if P[0]>P[-1] or any(v not in P for v in range(6,6+t)):
            continue
        pos = neg = 0
        for i,j in combinations(range(6),2):
            u,v = sorted((P[i],P[j]))
            if v<6:
                if (v-u in (1,5)) != (j==i+1):
                    break
            else:
                bit = 1<<es.index((u,v))
                if j==i+1:
                    pos |= bit
                else:
                    neg |= bit
        else:
            rules.add((pos,neg))
    arr = np.arange(1<<len(es))
    good = np.ones(len(arr),dtype=bool)
    clauses = []
    for pos,neg in sorted(rules):
        good[(arr & (pos|neg))==pos] = False
        clauses.append([*bits(neg),*(len(es)+i for i in bits(pos))])
    return clauses,good

T1,g1 = local(1)
T2,g2 = local(2)
M = list(map(int,np.flatnonzero(g1)))
counts = [sum(bool(g2[a|(b<<6)|(e<<12)]) for a in M for b in M) for e in range(2)]
assert (len(M),counts)==(52,[2260,2542])

class Game:
    def __init__(self,B,k):
        n = len(B)
        b = np.array(B,dtype=np.uint32)
        cover = np.zeros((n,)*k,dtype=np.uint32)
        for i in range(k):
            cover |= b.reshape((1,)*i+(n,)+(1,)*(k-i-1))
        self.safe = ((1<<n)-1)^cover
        self.moves = [list(bits(x)) for x in B]
        self.tabs = [np.array([expand(x<<i,B) for x in range(1<<min(8,n-i))],dtype=np.uint32)
                     for i in range(0,n,8)]
    def step(self,F):
        G = np.zeros_like(F)
        for i,t in enumerate(self.tabs):
            G |= t[(F>>(8*i))&255]
        for ax in range(F.ndim):
            V = G.swapaxes(0,ax)
            G = np.stack([np.bitwise_and.reduce(V[L],axis=0) for L in self.moves]).swapaxes(0,ax)
        return G & self.safe
    def fixed(self,F=None):
        F = self.safe if F is None else F
        while not np.array_equal(F,(G:=self.step(F))):
            assert not np.any(G & ~F)
            F = G
        return F

def trap(C,B):
    full = (1<<len(B))-1
    a,b,c = C
    left = full & ~(B[a]|B[b]|B[c])
    blocked = {}
    if left:
        for D in product(*(bits(B[x]) for x in C)):
            i,j,k = D
            away = full & ~(B[i]|B[j]|B[k])
            hit = left & ~expand(away,B)
            for r in bits(hit):
                blocked[r] = D
            left ^= hit
            if not left:
                break
    return left,blocked

def audit(A,F=None):
    n = len(A)
    B = [x|1<<i for i,x in enumerate(A)]
    reach = 1
    while (new:=expand(reach,B))!=reach:
        reach = new
    assert reach==(1<<n)-1
    for U in combinations(range(n),6):
        S = sum(1<<i for i in U)
        if sorted((A[i]&S).bit_count() for i in U)==[1,1,2,2,2,2]:
            reach = 1<<U[0]
            while (new:=expand(reach,B)&S)!=reach:
                reach = new
            assert reach!=S,("P6",U)
    if F is not None:
        Cs = list(combinations_with_replacement(range(n),F.ndim))
        replies = {D:expand(int(F[D]),B) for D in Cs}
        count = states = 0
        for C in Cs:
            f = int(F[C])
            assert f and all(not (f&B[c]) for c in C)
            states += f.bit_count()
            for D in product(*(bits(B[c]) for c in C)):
                assert not (f & ~replies[tuple(sorted(D))])
                count += 1
        print("Independent evasion audit: cops",F.ndim,"placements",len(Cs),
              "states",states,"placement/move pairs",count,flush=True)
        if F.ndim==3:
            print("COUNTEREXAMPLE adjacency masks",A,"six-subsets",comb(n,6),
                  "fixed point in lexicographic multiset order",[int(F[C]) for C in Cs],flush=True)

def seed(n,j,rng,incumbent):
    if j==4 and incumbent is not None:
        return incumbent[:]
    if j in (0,1,3,4):
        # Petersen and KG(6,2) have the same rooted hexagon. Start from
        # asymmetric multiplicities, then allow arbitrary SAT edits, not just twins.
        q = 6 if j==3 else 5
        H = [(0,2),(1,3),(0,4),(1,2),(0,3),(1,4)]
        labels = H+[p for p in combinations(range(q),2) if p not in H]
        order = list(range(len(labels)))
        clones = order[:]
        rng.shuffle(clones)
        order += clones[:n-len(order)]
        while len(order)<n:
            order.append(rng.randrange(len(labels)))
        return [sum(1<<v for v in range(n) if set(labels[order[u]]).isdisjoint(labels[order[v]]))
                for u in range(n)]
    def tight(u,v):
        if v<6:
            return v-u in (1,5)
        if u<6:
            if v<8:
                return u%2==v-6
            return (u-(v-8 if v<14 else v-13))%6 in (0,3)
        return 8<=u<14<=v and ((v-14)-(u-8))%6 in (0,1,3,4)
    order = list(range(20))+rng.sample(range(20),n-20)
    return [sum(1<<v for v in range(n) if order[u]!=order[v] and tight(*sorted((order[u],order[v]))))
            for u in range(n)]

def trial(n,j,seconds,incumbent):
    start = monotonic()
    V = range(n)
    X = range(6,n)
    full = (1<<n)-1
    rng = random.Random(1000*n+j)
    root = (0,0,1)
    Cs = list(combinations_with_replacement(V,3))
    ix = tuple(np.asarray(Cs).T)
    distinct = list(combinations(V,3))
    initial = seed(n,j,rng,incumbent)
    assert next(paths6(initial),None) is None
    stats = Counter()
    best = None
    status = "TIMEOUT"
    with Minisat22() as s:
        top = 1
        s.add_clause([1])
        def var():
            nonlocal top
            top += 1
            return top
        def add(L):
            K = set(L)
            if 1 not in K and not any(-a in K for a in K):
                s.add_clause(list(K-{-1}))
        cache = {}
        def AND(L):
            K = frozenset(L)-{1}
            if -1 in K or any(-a in K for a in K):
                return -1
            if len(K)<=1:
                return next(iter(K),1)
            if K not in cache:
                g = cache[K] = var()
                for a in K:
                    s.add_clause([-g,a])
                s.add_clause([g]+[-a for a in K])
            return cache[K]
        edges = list(combinations(V,2))
        rng.shuffle(edges)
        E = [[1]*n for _ in V]
        for u,v in edges:
            E[u][v] = E[v][u] = (1 if v-u in (1,5) else -1) if v<6 else var()
        def instantiate(L,T):
            W = L+[-v for v in L]
            s.append_formula([[W[i] for i in rule] for rule in T])
        for x in X:
            instantiate(E[x][:6],T1)
        for x,y in combinations(X,2):
            instantiate(E[x][:6]+E[y][:6]+[E[x][y]],T2)

        def away(C,r):
            return AND(-E[c][r] for c in C)
        domcuts = set()
        def nodom(C):
            if C not in domcuts:
                domcuts.add(C)
                add(away(C,r) for r in V if r not in C)
        for C in distinct:
            if j==1 or (C[2]<6 and all(any(E[c][h]==1 for c in C) for h in range(6))):
                nodom(C)
        Q,cuts = {},set()
        def register(C):
            if C not in Q:
                Q[C] = {}
                for r in V:
                    safe = away(C,r)
                    if safe!=-1:
                        q = Q[C][r] = var()
                        add((-q,safe))
                add(Q[C].values())
        def learn(C,blocked):
            register(C)
            for r,D in blocked.items():
                key = (C,r,D)
                if key not in cuts:
                    cuts.add(key)
                    add([-Q[C][r]]+[-E[c][d] for c,d in zip(C,D)]+
                        [AND((E[r][w],away(D,w))) for w in V])
        register(root)
        def prefs(A):
            return [E[u][v] if A[u]>>v&1 else -E[u][v] for u,v in edges if v>=6]
        s.set_phases(prefs(initial))
        assumptions = prefs(initial)
        refresh = 0
        first = True
        while (elapsed:=monotonic()-start)<seconds:
            if first:
                first = False
            elif elapsed<seconds*.67:
                if elapsed>=refresh:
                    A0 = best[1] if best and rng.random()<.75 else initial
                    # Initially freeze most edges except those incident to a
                    # few selected vertices. All assumptions expire before timeout.
                    free = set(rng.sample(list(V),rng.randint(2,6) if j!=3 else rng.randint(5,11)))
                    assumptions = [(E[u][v] if A0[u]>>v&1 else -E[u][v]) for u,v in edges
                                   if v>=6 and u not in free and v not in free]
                    s.set_phases(prefs(A0))
                    refresh = elapsed+1.35
            else:
                assumptions = []
            s.conf_budget(300)
            ok = s.solve_limited(assumptions=assumptions)
            if ok is None:
                continue
            if not ok:
                if assumptions:
                    stats["restricted_UNSAT"] += 1
                    refresh = 0
                    continue
                status = "EXHAUSTED"
                break
            model = s.get_model()
            A = [0]*n
            for u,v in edges:
                e = E[u][v]
                if e==1 or (e>1 and model[e-1]>0):
                    A[u] |= 1<<v
                    A[v] |= 1<<u
            B = [a|1<<i for i,a in enumerate(A)]
            reach = 1
            while (new:=expand(reach,B))!=reach:
                reach = new
            if reach!=full:
                add(E[u][v] for u in bits(reach) for v in bits(full^reach))
                stats["disconnected_cut"] += 1
                continue
            stats["connected_models"] += 1
            P = list(islice(paths6(A),72))
            for p in P:
                add(-E[p[a]][p[b]] if b==a+1 else E[p[a]][p[b]] for a,b in combinations(range(6),2))
            stats["path_cuts"] += len(P)
            if not P or stats["connected_models"]%7==0:
                dom = [C for C in distinct if B[C[0]]|B[C[1]]|B[C[2]]==full]
                for C in rng.sample(dom,min(len(dom),12)):
                    nodom(C)
            if not P:
                stats["P6_free"] += 1
                needs3 = bool(Game(B,2).fixed().all())
                stats["needs_at_least_3" if needs3 else "at_most_2"] += 1
                if not dom:
                    stats["free_no_dom3"] += 1
            left,bl = trap(root,B)
            if not left:
                learn(root,bl)
                if not P:
                    stats["free_root_wins"] += 1
                continue
            chosen = {r:D for r,D in bl.items() if model[Q[root][r]-1]>0}
            if chosen:
                learn(root,chosen)
            if P:
                continue
            stats["free_pass_root"] += 1
            game = Game(B,3)
            F = game.step(game.safe)
            assert int(F[root])==left
            winners = [Cs[i] for i in np.flatnonzero(F[ix]==0)]
            score = (int(not needs3),len(dom),len(winners))
            if best is None or score<best[0]:
                best = (score,A)
            if winners:
                stats["free_other_wins"] += 1
                winners.sort(key=lambda C:int(game.safe[C]).bit_count())
                other = [C for C in winners if C not in Q and game.safe[C]]
                for C in dict.fromkeys([winners[0],winners[-1],*rng.sample(other,min(3,len(other)))]):
                    rem,b = trap(C,B)
                    assert not rem
                    learn(C,b)
                continue
            stats["full_game"] += 1
            F = game.fixed(F)
            if F.all():
                audit(A,F)
                status = "CERTIFIED"
                break
            stats["full_cops_win"] += 1
            add(-E[u][v] if A[u]>>v&1 else E[u][v] for u,v in edges)
        print(n,j,status,dict(stats),"best (two cops suffice?, dom3, winning triple starts)",
              best[0] if best else None,"conditional cuts",len(cuts),flush=True)
    return status,stats,best

for n in (25,26):
    totals = Counter()
    best = None
    for j in range(5):
        status,stats,obj = trial(n,j,25.5,best[1] if best else None)
        totals.update(stats)
        if obj is not None and (best is None or obj[0]<best[0]):
            best = obj
        if status!="TIMEOUT":
            break
    print("ORDER",n,dict(totals),"placement count",comb(n+2,3),flush=True)
    if best:
        score,A = best
        B = [a|1<<i for i,a in enumerate(A)]
        F2 = Game(B,2).fixed()
        audit(A,F2 if F2.all() else None)
        G = Game(B,3)
        F = G.step(G.safe)
        wins = [C for C in combinations_with_replacement(range(n),3) if not F[C]]
        assert len(wins)==score[-1]
        C = min(wins,key=lambda C:(int(G.safe[C]).bit_count(),C)) if wins else None
        print("Audited root survivor:",score,"open adjacency masks",A,
              "six-subsets",comb(n,6),"two-turn robber start mask vs (0,0,1)",int(F[0,0,1]),
              "winning placement and safe starts -> first cop move",(C,trap(C,B)) if C else None,flush=True)
    if status=="CERTIFIED":
        break
```
