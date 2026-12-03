```python
from itertools import permutations, combinations, combinations_with_replacement, product, islice
from collections import Counter
from time import monotonic
from math import comb
import random
import numpy as np
from pysat.solvers import Minisat22

# Self-contained: no files from earlier sandbox calls are required.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def expand(x, B):
    z = 0
    for i in bits(x):
        z |= B[i]
    return z

def paths(A):
    def dfs(p, avail):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        row = A[p[-1]]
        for w in bits(avail & row):
            yield from dfs(p+(w,), avail & ~row)
    for i in range(len(A)):
        yield from dfs((i,), ((1<<len(A))-1) ^ (1<<i))

def templates(t):
    # Partial edge assignments inducing a P6 using ALL t exterior vertices.
    pairs = [(h,v) for v in range(6,6+t) for h in range(6)]
    if t == 2:
        pairs.append((6,7))
    idx = {p:i for i,p in enumerate(pairs)}
    patterns = set()
    for P in permutations(range(6+t),6):
        if P[0] > P[-1] or not set(range(6,6+t)).issubset(P):
            continue
        pos = neg = 0
        for i,j in combinations(range(6),2):
            u,v = sorted((P[i],P[j]))
            need = j == i+1
            if v < 6:
                if ((v-u in (1,5)) != need):
                    break
            elif need:
                pos |= 1<<idx[u,v]
            else:
                neg |= 1<<idx[u,v]
        else:
            patterns.add((pos,neg))
    width = len(pairs)
    good = np.ones(1<<width,dtype=bool)
    assignments = np.arange(1<<width)
    cnf = []
    for pos,neg in sorted(patterns):
        good[(assignments & (pos|neg)) == pos] = False
        cnf.append(tuple(bits(neg))+tuple(width+i for i in bits(pos)))
    return cnf,good

T1, good1 = templates(1)
T2, good2 = templates(2)
M = list(map(int,np.flatnonzero(good1)))
pairs_ok = [sum(bool(good2[a|(b<<6)|(e<<12)]) for a in M for b in M) for e in range(2)]
assert len(M) == 52 and pairs_ok == [2260,2542]
print("local CNF templates:",len(T1),len(T2),"valid masks:",len(M),"valid ordered pairs:",pairs_ok,flush=True)

def traps(C,B):
    a,b,c = C
    left = ((1<<len(B))-1) & ~(B[a]|B[b]|B[c])
    blocked = {}
    if left:
        for D in product(*(bits(B[i]) for i in C)):
            i,j,k = D
            hit = left & ~expand(((1<<len(B))-1) & ~(B[i]|B[j]|B[k]),B)
            for r in bits(hit):
                blocked[r] = D
            left ^= hit
            if not left:
                break
    return left,blocked

class Game:
    def __init__(self,B):
        n = len(B)
        b = np.array(B,dtype=np.uint32)
        self.safe = ((1<<n)-1) ^ (b[:,None,None]|b[None,:,None]|b[None,None,:])
        self.moves = [list(bits(x)) for x in B]
        self.tabs = [np.array([expand(x<<i,B) for x in range(1<<min(8,n-i))],dtype=np.uint32)
                     for i in range(0,n,8)]
    def step(self,F):
        G = np.zeros_like(F)
        for i,tab in enumerate(self.tabs):
            G |= tab[(F>>(8*i))&255]
        for axis in range(3):
            V = G.swapaxes(axis,0)
            G = np.stack([np.bitwise_and.reduce(V[L],axis=0) for L in self.moves]).swapaxes(axis,0)
        return G & self.safe

def audit(A,F=None):
    n = len(A)
    B = [x|1<<i for i,x in enumerate(A)]
    reach = 1
    while (new:=expand(reach,B)) != reach:
        reach = new
    assert reach == (1<<n)-1
    for U in combinations(range(n),6):
        S = sum(1<<i for i in U)
        if sorted((S&A[u]).bit_count() for u in U) == [1,1,2,2,2,2]:
            reach = 1<<U[0]
            while (new:=expand(reach,B)&S) != reach:
                reach = new
            assert reach != S, U
    if F is not None:
        Cs = list(combinations_with_replacement(range(n),3))
        replies = {D:expand(int(F[D]),B) for D in Cs}
        count = 0
        for C in Cs:
            f = int(F[C])
            assert f and not (f & (B[C[0]]|B[C[1]]|B[C[2]]))
            for D in product(*(bits(B[c]) for c in C)):
                assert not (f & ~replies[tuple(sorted(D))])
                count += 1
        print("CERTIFIED: adjacency masks",A,"six-subsets",comb(n,6),"legal placement/move pairs",count,
              "fixed point in lexicographic multiset order",[int(F[C]) for C in Cs],flush=True)

def run(n,j,seconds):
    start = monotonic()
    rng = random.Random(1000*n+j)
    V = range(n)
    X = range(6,n)
    full = (1<<n)-1
    root = (0,0,1)
    Cs = list(combinations_with_replacement(V,3))
    distinct = list(combinations(V,3))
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
            if -1 in K or any(-i in K for i in K):
                return -1
            if len(K)<=1:
                return next(iter(K),1)
            if K not in gates:
                g = gates[K] = var()
                for x in K:
                    s.add_clause([-g,x])
                s.add_clause([g]+[-x for x in K])
            return gates[K]
        E = [[1]*n for _ in V]
        edges = list(combinations(V,2))
        rng.shuffle(edges)
        for u,v in edges:
            E[u][v] = E[v][u] = (1 if v-u in (1,5) else -1) if v<6 else var()
        def instantiate(L,T):
            W = L+[-x for x in L]
            s.append_formula([[W[i] for i in row] for row in T])
        for x in X:
            instantiate(E[x][:6],T1)
        for x,y in combinations(X,2):
            instantiate(E[x][:6]+E[y][:6]+[E[x][y]],T2)
        # A shortest path is induced, hence distance to the root set is <=4.
        prev = {v:-AND(-E[v][h] for h in range(6)) for v in X}
        for level in (2,3,4):
            curr = {v:var() if level<4 else 1 for v in X}
            for v in X:
                add([-curr[v],prev[v]]+[AND((E[v][w],prev[w])) for w in X if w!=v])
            prev = curr
        def outside(D,w):
            return AND(-E[d][w] for d in D)
        domcuts = set()
        def nodom(C):
            if C not in domcuts:
                domcuts.add(C)
                add(outside(C,w) for w in V if w not in C)
        for C in distinct:
            if (j==4 or (j==3 and C[1]<6) or
                (C[2]<6 and all(any(E[c][h]==1 for c in C) for h in range(6)))):
                nodom(C)
        starts, cuts = {},set()
        def register(C):
            if C not in starts:
                Q = {}
                for r in V:
                    safe = outside(C,r)
                    if safe != -1:
                        Q[r] = var()
                        add((-Q[r],safe))
                add(Q.values())
                starts[C] = Q
        def opening(C,blocked):
            register(C)
            for r,D in blocked.items():
                key = (C,r,D)
                if key not in cuts:
                    cuts.add(key)
                    add([-starts[C][r]]+[-E[c][d] for c,d in zip(C,D)]+
                        [AND((E[r][w],outside(D,w))) for w in V])
        register(root)
        masks = {x:rng.choice(M) for x in X}
        # In two runs, prefer a noisy version of the tight example, by SAT
        # phases ONLY. No attachment, exterior edge, or symmetry is required.
        def base(u,v):
            if u>v:
                u,v = v,u
            if u==v:
                return False
            if v<6:
                return v-u in (1,5)
            if u<6:
                if v<8:
                    return u%2==v-6
                h = v-8 if v<14 else v-14+1
                return (u-h)%6 in (0,3)
            return 8<=u<14<=v<20 and ((v-14)-(u-8))%6 in (0,1,3,4)
        labels = list(range(20))+[rng.randrange(20) for _ in range(n-20)]
        phases = []
        for u,v in edges:
            if v<6:
                continue
            if j in (3,4):
                val = base(labels[u],labels[v]) ^ (rng.random()<.045)
            else:
                val = bool((masks[v]>>u)&1) if u<6 else rng.random() < (.24,.48,.72)[j]
            phases.append(E[u][v] if val else -E[u][v])
        s.set_phases(phases)
        while monotonic()-start < seconds:
            s.conf_budget(300)
            result = s.solve_limited()
            if result is None:
                continue
            if not result:
                status = "EXHAUSTED"
                break
            model = s.get_model()
            A = [0]*n
            for u,v in edges:
                e = E[u][v]
                if e==1 or (e>1 and model[e-1]>0):
                    A[u] |= 1<<v
                    A[v] |= 1<<u
            B = [m | (1<<i) for i,m in enumerate(A)]
            reach = 1
            while (new:=expand(reach,B)) != reach:
                reach = new
            assert reach == full
            stats["models"] += 1
            P = list(islice(paths(A),72))
            for p in P:
                add(-E[p[i]][p[k]] if k==i+1 else E[p[i]][p[k]] for i,k in combinations(range(6),2))
            stats["path_cuts"] += len(P)
            if not P:
                stats["P6_free"] += 1
            if not P or j in (2,3):
                dom = [C for C in distinct if B[C[0]]|B[C[1]]|B[C[2]]==full]
                if not P and not dom:
                    stats["free_no_dom3"] += 1
                if j!=0:
                    for C in rng.sample(dom,min(12,len(dom))):
                        nodom(C)
            left,blocked = traps(root,B)
            if not left:
                opening(root,blocked)
                if not P:
                    stats["free_root_wins"] += 1
                continue
            if P:
                continue
            stats["free_pass_root"] += 1
            game = Game(B)
            F = game.step(game.safe)
            assert int(F[root]) == left
            winners = [C for C in Cs if F[C]==0]
            if winners:
                stats["free_other_wins"] += 1
                score = (len(dom),len(winners))
                winners.sort(key=lambda C:int(game.safe[C]).bit_count())
                if best is None or score<best[0]:
                    C = winners[-1]
                    rem,cert = traps(C,B)
                    assert not rem
                    best = (score,A,C,cert)
                choices = [winners[0],winners[-1]]
                if j:
                    choices += rng.sample(winners,min(2,len(winners)))
                for C in dict.fromkeys(choices):
                    rem,b = traps(C,B)
                    assert not rem
                    opening(C,b)
                continue
            stats["full_game"] += 1
            while not np.array_equal(F,(G:=game.step(F))):
                F = G
            if all(F[C] for C in Cs):
                audit(A,F)
                status = "CERTIFIED"
                break
            stats["full_cops_win"] += 1
            add(-E[u][v] if A[u]>>v&1 else E[u][v] for u,v in edges)
        print(n,j,status,dict(stats),"best (dom3, two-turn winning starts)",best[0] if best else None,
              "opening cuts",len(cuts),"SAT conflicts",s.accum_stats()["conflicts"],flush=True)
    return status,stats,best

for n in (20,21):
    total = Counter()
    best = None
    for j in range(5):
        status,stats,b = run(n,j,26)
        total.update(stats)
        if b is not None and (best is None or b[0]<best[0]):
            best = b
        if status!="TIMEOUT":
            break
    print("ORDER",n,"total",dict(total),"placements",comb(n+2,3),flush=True)
    if best:
        audit(best[1])
        print("Closest root survivor: (score, adjacency masks, winning start, safe robber -> first cop move)",
              best,"six-subsets independently checked",comb(n,6),flush=True)
    if status=="CERTIFIED":
        break
```
