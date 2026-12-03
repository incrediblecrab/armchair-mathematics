```python
from itertools import combinations as combs, combinations_with_replacement as multis, permutations, product, islice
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

def expand(S,B):
    z = 0
    for v in bits(S):
        z |= B[v]
    return z

def paths(A):
    def dfs(p,allow):
        if len(p)==6:
            if p[0]<p[-1]:
                yield p
            return
        a = A[p[-1]]
        for v in bits(a & allow):
            yield from dfs(p+(v,),allow & ~a)
    full = (1<<len(A))-1
    for v in range(len(A)):
        yield from dfs((v,),full^(1<<v))

def local(t):
    es = [(h,v) for v in range(6,6+t) for h in range(6)] + ([(6,7)] if t==2 else [])
    rules = set()
    for P in permutations(range(6+t),6):
        if P[0]>P[-1] or any(v not in P for v in range(6,6+t)):
            continue
        pos = neg = 0
        for i,j in combs(range(6),2):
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
    m = np.arange(1<<len(es))
    good = np.ones(len(m),dtype=bool)
    templates = []
    for pos,neg in sorted(rules):
        good[(m & (pos|neg))==pos] = False
        templates.append([*bits(neg),*(len(es)+i for i in bits(pos))])
    return templates,good

T1,g1 = local(1)
T2,g2 = local(2)
M = list(map(int,np.flatnonzero(g1)))
pair_counts = [sum(bool(g2[a|(b<<6)|(e<<12)]) for a in M for b in M) for e in range(2)]
assert (len(M),pair_counts)==(52,[2260,2542])
print("Single masks / ordered pair counts:",len(M),pair_counts,flush=True)

class Game:
    def __init__(self,B,k):
        n = len(B)
        full = (1<<n)-1
        b = np.array(B,dtype=np.uint32)
        cover = np.zeros((n,)*k,dtype=np.uint32)
        for i in range(k):
            cover |= b.reshape((1,)*i+(n,)+(1,)*(k-i-1))
        self.safe = full ^ cover
        self.moves = [list(bits(x)) for x in B]
        self.tabs = [np.array([expand(x<<i,B) for x in range(1<<min(8,n-i))],dtype=np.uint32)
                     for i in range(0,n,8)]
    def step(self,F):
        G = np.zeros_like(F)
        for i,tab in enumerate(self.tabs):
            G |= tab[(F>>(8*i))&255]
        for ax in range(F.ndim):
            V = G.swapaxes(0,ax)
            G = np.stack([np.bitwise_and.reduce(V[L],axis=0) for L in self.moves]).swapaxes(0,ax)
        return G & self.safe
    def fixed(self):
        F = self.safe
        steps = 0
        while not np.array_equal(F,(G:=self.step(F))):
            assert not np.any(G & ~F)
            F = G
            steps += 1
        return F,steps

def audit(A,F=None):
    n = len(A)
    B = [x|1<<i for i,x in enumerate(A)]
    reach = 1
    while (new:=expand(reach,B))!=reach:
        reach = new
    assert reach==(1<<n)-1
    for U in combs(range(n),6):
        S = sum(1<<i for i in U)
        if sorted((A[i]&S).bit_count() for i in U)==[1,1,2,2,2,2]:
            reach = 1<<U[0]
            while (new:=expand(reach,B)&S)!=reach:
                reach = new
            assert reach!=S,("P6",U)
    if F is not None:
        Cs = list(multis(range(n),3))
        reply = {C:expand(int(F[C]),B) for C in Cs}
        count = 0
        for C in Cs:
            f = int(F[C])
            assert f and not (f & (B[C[0]]|B[C[1]]|B[C[2]]))
            for D in product(*(bits(B[c]) for c in C)):
                assert not (f & ~reply[tuple(sorted(D))])
                count += 1
        print("CERTIFIED adjacency masks:",A,"six-subsets:",comb(n,6),"legal moves checked:",count,
              "fixed point in lexicographic multiset order:",[int(F[C]) for C in Cs],flush=True)

def trial(n,j,sec):
    start = monotonic()
    V = range(n)
    X = range(6,n)
    full = (1<<n)-1
    Cs = list(multis(V,3))
    indices = tuple(np.asarray(Cs).T)
    distinct = list(combs(V,3))
    rng = random.Random(1000*n+j)
    root = (0,0,1)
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
            if 1 not in K and not any(-x in K for x in K):
                s.add_clause(list(K-{-1}))
        gates = {}
        def AND(L):
            K = frozenset(L)-{1}
            if -1 in K or any(-x in K for x in K):
                return -1
            if len(K)<=1:
                return next(iter(K),1)
            if K not in gates:
                g = gates[K] = var()
                for x in K:
                    s.add_clause([-g,x])
                s.add_clause([g]+[-x for x in K])
            return gates[K]

        edges = list(combs(V,2))
        rng.shuffle(edges)
        E = [[1]*n for _ in V]
        for u,v in edges:
            E[u][v] = E[v][u] = (1 if v-u in (1,5) else -1) if v<6 else var()
        def instantiate(L,T):
            W = L+[-x for x in L]
            s.append_formula([[W[i] for i in row] for row in T])
        for x in X:
            instantiate(E[x][:6],T1)
        for x,y in combs(X,2):
            instantiate(E[x][:6]+E[y][:6]+[E[x][y]],T2)

        prev = {v:-AND(-e for e in E[v][:6]) for v in X}
        for level in (2,3,4):
            curr = {v:var() if level<4 else 1 for v in X}
            for v in X:
                add([-curr[v],prev[v]]+[AND((E[v][w],prev[w])) for w in X if w!=v])
            prev = curr

        guard = var()
        # Trials 3 and 4 temporarily prefer a core with no dominated vertices.
        # All core cuts are guarded; none can exclude a graph in the unrestricted phase.
        if j>=3:
            for u in V:
                for v in V:
                    if u!=v:
                        add([-guard,-E[u][v]]+[AND((E[u][w],-E[v][w])) for w in V if w not in (u,v)])
        def outside(D,r):
            return AND(-E[d][r] for d in D)
        nodoms = set()
        def nodom(C):
            if C not in nodoms:
                nodoms.add(C)
                add(outside(C,r) for r in V if r not in C)
        for C in distinct:
            if j in (2,4) or (C[2]<6 and all(any(E[c][h]==1 for c in C) for h in range(6))):
                nodom(C)

        Q,seen = {},set()
        def register(C):
            if C not in Q:
                q = {}
                for r in V:
                    a = outside(C,r)
                    if a!=-1:
                        q[r] = var()
                        add((-q[r],a))
                add(q.values())
                Q[C] = q
        def learn(C,blocked):
            register(C)
            for r,D in blocked.items():
                key = (C,r,D)
                if key not in seen:
                    seen.add(key)
                    add([-Q[C][r]]+[-E[c][d] for c,d in zip(C,D)]+
                        [AND((E[r][w],outside(D,w))) for w in V])
        register(root)
        masks = {x:rng.choice(M) for x in X}
        phases = []
        for u,v in edges:
            if v>=6:
                val = bool(masks[v] & (1<<u)) if u<6 else rng.random()<(.32,.54,.42,.27,.39)[j]
                phases.append(E[u][v] if val else -E[u][v])
        s.set_phases(phases)
        core_possible = j>=3

        while monotonic()-start<sec:
            core = core_possible and monotonic()-start<.65*sec
            s.conf_budget(300)
            ok = s.solve_limited(assumptions=[guard if core else -guard])
            if ok is None:
                continue
            if not ok:
                if core:
                    core_possible = False
                    stats["core_UNSAT"] += 1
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
            assert reach==full
            if core:
                assert all(B[u]&~B[v] for u in V for v in bits(A[u]))
            stats["models"] += 1
            P = list(islice(paths(A),72))
            for p in P:
                add(-E[p[a]][p[b]] if b==a+1 else E[p[a]][p[b]] for a,b in combs(range(6),2))
            stats["path_cuts"] += len(P)
            if not P:
                stats["P6_free"] += 1
                stats["free_core_phase"] += int(core)
            dom = []
            if not P or (j in (1,3) and stats["models"]%3==0):
                dom = [C for C in distinct if B[C[0]]|B[C[1]]|B[C[2]]==full]
                if not P and not dom:
                    stats["free_no_dom3"] += 1
                for C in rng.sample(dom,min(len(dom),12 if j else 2)):
                    nodom(C)

            def trap(C,required=None):
                a,b,c = C
                left = full & ~(B[a]|B[b]|B[c])
                if required is not None:
                    left &= required
                blocked = {}
                if left:
                    for D in product(*(bits(B[x]) for x in C)):
                        i,k,l = D
                        outside_mask = full & ~(B[i]|B[k]|B[l])
                        hit = [r for r in bits(left) if not B[r]&outside_mask]
                        for r in hit:
                            blocked[r] = D
                            left ^= 1<<r
                        if not left:
                            break
                return left,blocked

            left,bl = trap(root)
            if not left:
                learn(root,bl)
                if not P:
                    stats["free_root_wins"] += 1
                continue
            if j:
                selected = {r:D for r,D in bl.items() if model[Q[root][r]-1]>0}
                if selected:
                    learn(root,selected)
            if P and (j!=3 or stats["models"]%11):
                continue
            game = Game(B,3)
            F = game.step(game.safe)
            assert int(F[root])==left
            winners = [Cs[i] for i in np.flatnonzero(F[indices]==0)]
            if not P:
                stats["free_pass_root"] += 1
                if not dom:
                    stats["free_pass_root_no_dom3"] += 1
                score = (len(dom),len(winners))
                if best is None or score<best[0]:
                    best = (score,A)
            if winners:
                if not P:
                    stats["free_other_wins"] += 1
                ordered = sorted(winners,key=lambda C:int(game.safe[C]).bit_count())
                other = [C for C in ordered if C not in Q and game.safe[C]]
                for C in dict.fromkeys([ordered[0],ordered[-1],*rng.sample(other,min(len(other),2+j//2))]):
                    rem,b = trap(C)
                    assert not rem
                    learn(C,b)
                continue
            if not P:
                stats["full_game"] += 1
                F,rounds = game.fixed()
                if all(F[C] for C in Cs):
                    audit(A,F)
                    status = "CERTIFIED"
                    break
                stats["full_cops_win"] += 1
                add(-E[u][v] if A[u]>>v&1 else E[u][v] for u,v in edges)
        print(n,j,status,dict(stats),"best (dom3, two-turn winners):",best[0] if best else None,
              "opening cuts:",len(seen),"conflicts:",s.accum_stats()["conflicts"],flush=True)
    return status,stats,best

for n in (22,23):
    totals = Counter()
    best = None
    for j in range(5):
        status,stats,obj = trial(n,j,26)
        totals.update(stats)
        if obj is not None and (best is None or obj[0]<best[0]):
            best = obj
        if status!="TIMEOUT":
            break
    print("ORDER",n,dict(totals),"cop multisets",comb(n+2,3),flush=True)
    if best:
        score,A = best
        audit(A)
        B = [a|1<<i for i,a in enumerate(A)]
        detail = []
        for k in (1,2,3):
            F,rounds = Game(B,k).fixed()
            counts = [int(F[C]).bit_count() for C in multis(range(n),k)]
            detail.append((k,min(counts),max(counts),sum(counts),rounds))
        print("Closest root survivor:",score,"open adjacency masks",A,"six-subsets checked",comb(n,6),
              "fixed points (cops,min/max safe starts,total multiset states,strict iterations):",detail,flush=True)
    if status=="CERTIFIED":
        break
```
