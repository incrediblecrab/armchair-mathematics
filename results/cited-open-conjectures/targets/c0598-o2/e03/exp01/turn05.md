```python
from itertools import combinations as pairs, combinations_with_replacement as multis, permutations, product, islice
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

def paths(A):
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
        for i,j in pairs(range(6),2):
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
print("Local masks and ordered pair counts:",len(M),counts,flush=True)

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
        for i,j,k in product(*(bits(B[x]) for x in C)):
            away = full & ~(B[i]|B[j]|B[k])
            for r in list(bits(left)):
                if not B[r]&away:
                    blocked[r] = (i,j,k)
                    left ^= 1<<r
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
    for U in pairs(range(n),6):
        S = sum(1<<i for i in U)
        if sorted((A[i]&S).bit_count() for i in U)==[1,1,2,2,2,2]:
            reach = 1<<U[0]
            while (new:=expand(reach,B)&S)!=reach:
                reach = new
            assert reach!=S,("P6",U)
    if F is not None:
        Cs = list(multis(range(n),3))
        replies = {D:expand(int(F[D]),B) for D in Cs}
        count = 0
        for C in Cs:
            f = int(F[C])
            assert f and not (f & (B[C[0]]|B[C[1]]|B[C[2]]))
            for D in product(*(bits(B[c]) for c in C)):
                assert not (f & ~replies[tuple(sorted(D))])
                count += 1
        print("CERTIFIED: adjacency masks",A,"six-subsets",comb(n,6),"legal moves",count,
              "fixed point in lexicographic multiset order",[int(F[C]) for C in Cs],flush=True)

def seed_graph(n,j,rng):
    def graph(m,adj):
        return [sum(1<<v for v in range(m) if v!=u and adj(*sorted((u,v)))) for u in range(m)]
    def tight(u,v):
        if v<6:
            return v-u in (1,5)
        if u<6:
            if v<8:
                return u%2==v-6
            return (u-(v-8 if v<14 else v-13))%6 in (0,3)
        return 8<=u<14<=v and ((v-14)-(u-8))%6 in (0,1,3,4)
    if j in (0,4):
        A = graph(20,tight)
    elif j==1:
        A = [52258,295173,159242,821780,918056,847633,4096,1048576,52258,691260,101157,
             2070317,2112,65572,885029,216875,322560,821780,739386,412216,2176]
    elif j==2:
        A = [76898,3077,538762,97364,598184,28817,565385,531572,262144,131072,538763,
             619663,109740,957565,526376,12352,530457,8704,8448,93396]
    else:
        # A rooted C6 in KG(7,2). This seed has dominating triples, which
        # subsequent lazy cuts must eliminate; no disjointness rule is imposed.
        H = [(0,2),(1,3),(0,4),(1,2),(0,3),(1,4)]
        labels = H+[p for p in pairs(range(7),2) if p not in H]
        A = graph(len(labels),lambda u,v:not set(labels[u]).intersection(labels[v]))
    while len(A)<n:
        v = len(A)
        w = rng.randrange(6 if j==4 else v)
        row = A[w] | ((1<<w) if rng.randrange(2) else 0)
        A.append(row)
        for u in bits(row):
            A[u] |= 1<<v
    assert next(paths(A),None) is None
    return A

def trial(n,j,seconds):
    start = monotonic()
    V = range(n)
    X = range(6,n)
    full = (1<<n)-1
    rng = random.Random(n*1000+j)
    root = (0,0,1)
    Cs = list(multis(V,3))
    ix = tuple(np.asarray(Cs).T)
    distinct = list(pairs(V,3))
    target = seed_graph(n,j,rng)
    best = None
    stats = Counter()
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
        edges = list(pairs(V,2))
        rng.shuffle(edges)
        E = [[1]*n for _ in V]
        for u,v in edges:
            E[u][v] = E[v][u] = (1 if v-u in (1,5) else -1) if v<6 else var()
        def instantiate(L,T):
            W = L+[-v for v in L]
            s.append_formula([[W[i] for i in rule] for rule in T])
        for x in X:
            instantiate(E[x][:6],T1)
        for x,y in pairs(X,2):
            instantiate(E[x][:6]+E[y][:6]+[E[x][y]],T2)

        def away(C,r):
            return AND(-E[c][r] for c in C)
        domcuts = set()
        def nodom(C):
            if C not in domcuts:
                domcuts.add(C)
                add(away(C,r) for r in V if r not in C)
        for C in pairs(range(6),3):
            if all(any(E[c][h]==1 for c in C) for h in range(6)):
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
        s.set_phases(prefs(target))
        first = True
        refresh = 0
        assumptions = []
        while (elapsed:=monotonic()-start)<seconds:
            # Search near exact P6-free seeds, then lift EVERY edge assumption.
            # Only connectedness, local/path patterns, and verified cop cuts persist.
            if first:
                assumptions = prefs(target)
                first = False
                refresh = 0
            elif elapsed<seconds*.58:
                if elapsed>=refresh:
                    A0 = best[1] if best and rng.random()<.75 else target
                    fraction = rng.uniform(.26,.65)
                    frozen = {v for v in V if rng.random()<fraction}
                    assumptions = [(E[u][v] if A0[u]>>v&1 else -E[u][v]) for u,v in edges
                                   if v>=6 and u in frozen and v in frozen]
                    s.set_phases(prefs(A0))
                    refresh = elapsed+1.6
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
            P = list(islice(paths(A),96))
            for p in P:
                add(-E[p[a]][p[b]] if b==a+1 else E[p[a]][p[b]] for a,b in pairs(range(6),2))
            stats["path_cuts"] += len(P)
            if not P:
                stats["P6_free"] += 1
                if Game(B,2).fixed().all():
                    cclass = "needs_at_least_3"
                else:
                    cclass = "at_most_2"
                stats[cclass] += 1
            if not P or stats["connected_models"]%4==0:
                dom = [C for C in distinct if B[C[0]]|B[C[1]]|B[C[2]]==full]
                if not P and not dom:
                    stats["free_no_dom3"] += 1
                for C in rng.sample(dom,min(len(dom),12)):
                    nodom(C)
            left,bl = trap(root,B)
            if not left:
                learn(root,bl)
                if not P:
                    stats["free_root_wins"] += 1
                continue
            chosen = {r:D for r,D in bl.items() if model[Q[root][r]-1]>0}
            if chosen:
                learn(root,chosen)
            if P and (j!=4 or stats["connected_models"]%13):
                continue
            game = Game(B,3)
            F = game.step(game.safe)
            assert int(F[root])==left
            winners = [Cs[i] for i in np.flatnonzero(F[ix]==0)]
            if not P:
                stats["free_pass_root"] += 1
                score = (len(dom),len(winners))
                if best is None or score<best[0]:
                    best = (score,A,cclass)
            if winners:
                if not P:
                    stats["free_other_wins"] += 1
                winners.sort(key=lambda C:int(game.safe[C]).bit_count())
                other = [C for C in winners if C not in Q and game.safe[C]]
                for C in dict.fromkeys([winners[0],winners[-1],*rng.sample(other,min(3,len(other)))]):
                    rem,b = trap(C,B)
                    assert not rem
                    learn(C,b)
                continue
            if not P:
                stats["full_game"] += 1
                F = game.fixed(F)
                if F.all():
                    audit(A,F)
                    status = "CERTIFIED"
                    break
                stats["full_cops_win"] += 1
                add(-E[u][v] if A[u]>>v&1 else E[u][v] for u,v in edges)
        print(n,j,status,dict(stats),"best (dom3,winning starts)",best[0] if best else None,
              "opening cuts",len(cuts),"SAT conflicts",s.accum_stats()["conflicts"],flush=True)
    return status,stats,best

n = 24
totals = Counter()
best = None
for j in range(5):
    status,stats,obj = trial(n,j,51)
    totals.update(stats)
    if obj is not None and (best is None or obj[0]<best[0]):
        best = obj
    if status!="TIMEOUT":
        break
print("ORDER",n,dict(totals),"placement count",comb(n+2,3),flush=True)
if best:
    score,A,cclass = best
    audit(A)
    B = [a|1<<i for i,a in enumerate(A)]
    G = Game(B,3)
    F = G.step(G.safe)
    C = max((C for C in multis(range(n),3) if not F[C]),key=lambda C:int(G.safe[C]).bit_count(),
            default=None)
    print("Closest root survivor:",score,cclass,"adjacency masks",A,"six-subsets checked",comb(n,6),
          "winning opening and safe starts -> moves",(C,trap(C,B)) if C else None,flush=True)
```
