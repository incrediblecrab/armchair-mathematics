```python
import itertools as I
import time
from collections import Counter, defaultdict
from functools import lru_cache
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def enc(g, vs):
    return sum(((g[v] >> w) & 1) << j
               for j,(v,w) in enumerate(I.combinations(vs, 2)))

ONE, TWO = defaultdict(set), defaultdict(set)
for p in I.permutations(range(7)):
    if p[0] > p[-1]:
        continue
    g = [0]*7
    for v,w in zip(p,p[1:]):
        g[v] |= 1<<w
        g[w] |= 1<<v
    ONE[enc(g,range(6))].add(g[6])
    TWO[enc(g,range(5))].add((g[5]&31,g[6]&31,(g[5]>>6)&1))

def columns(M):
    return [sum(1<<j for j,t in enumerate(M) if t>>v&1) for v in range(10)]

def parts(col,vs,live):
    t = [live]
    for v in vs:
        t = [x & ~col[v] for x in t] + [x & col[v] for x in t]
    return t

def run(mask,seconds):
    start = time.monotonic()
    g = [0]*10
    def edge(v,w):
        g[v] |= 1<<w
        g[w] |= 1<<v
    for i in range(5): edge(i,i+1)
    for i in range(4): edge(i,6+i); edge(5,6+i)
    for j,(v,w) in enumerate(I.combinations(range(6,10),2)):
        if mask>>j&1: edge(v,w)
    N = [a|(1<<i) for i,a in enumerate(g)]
    K = (0,1,2,3)
    req = [(K,5)]+[(tuple(v for v in K if v!=i)+(4,),6+i) for i in K]
    col = columns(range(1024))
    live = (1<<1024)-1
    for vs in I.combinations(range(10),6):
        bad = ONE.get(enc(g,vs))
        if bad:
            P = parts(col,vs,live)
            for x in bad: live &= ~P[x]
    M = list(bits(live))
    nt = len(M)
    full = (1<<nt)-1
    col = columns(M)
    E = [[full]*nt for _ in range(2)]
    for vs in I.combinations(range(10),5):
        bad = TWO.get(enc(g,vs))
        if not bad: continue
        P = parts(col,vs,full)
        kill = defaultdict(int)
        for t,u,e in bad:
            if P[t]: kill[t,e] |= P[u]
        for (t,e),z in kill.items():
            for i in bits(P[t]): E[e][i] &= ~z
    Q = list(I.combinations_with_replacement(range(10),4))
    ids = {c:j for j,c in enumerate(Q)}
    dest = [sorted({ids[tuple(sorted(d))] for d in I.product(*(bits(N[i]) for i in c))})
            for c in Q]
    safe = [full&~(col[a]|col[b]|col[c]|col[d]) for a,b,c,d in Q]
    @lru_cache(None)
    def pred(s):
        z=0
        for t in bits(s): z |= E[1][t]
        return z

    # A conditional type pool must support the complete old-cop type
    # game as well as one mutually P7-free set of actual representatives.
    def fixed(pool):
        S = [s & pool for s in safe]
        while True:
            post = [pred(s) for s in S]
            nxt = []
            for j,s in enumerate(S):
                for d in dest[j]:
                    s &= post[d]
                    if not s: break
                nxt.append(s)
            if nxt==S: return S
            S=nxt

    S = fixed(full)
    obligations = {(d,r) for c,r in req for d in dest[ids[c]]}
    clauses = {S[d]&col[r] for d,r in obligations}
    oldt = [M.index(s) for s in N]
    # Connectedness lets winning cops first redeploy to any winning initial
    # placement, so a host with a winning robber state has no winning
    # initial placement. Require starts for every old four-cop placement.
    clauses.update(S)
    clauses.update(1<<t for t in oldt)
    small = []
    for z in sorted(clauses,key=int.bit_count):
        if all(w&~z for w in small): small.append(z)
    stats=Counter()
    pool=0
    with Solver(name='cadical195') as sat:
        for i in range(nt):
            for j in bits(full&~(E[0][i]|E[1][i])&~((1<<(i+1))-1)):
                sat.add_clause([-1-i,-1-j])
        for z in small: sat.add_clause([1+t for t in bits(z)])
        edges={}
        def evar(i,j):
            if i>j:i,j=j,i
            if (i,j) not in edges: edges[i,j]=nt+1+len(edges)
            return edges[i,j]

        # A representative is chosen for every active type, simultaneously.
        # Only the induced graph on representatives is used here, never the
        # unsound assumption that a particular representative is winning.
        def representative_cuts(ts,yes):
            n=10+len(ts)
            h=g.copy()+[0]*len(ts)
            variable={}
            for u,t in enumerate(ts,10):
                h[u]=M[t]
                for i in bits(M[t]):h[i]|=1<<u
                for v in range(10,u):
                    s=ts[v-10]
                    can0=bool(E[0][t]>>s&1)
                    can1=bool(E[1][t]>>s&1)
                    assert can0 or can1
                    if can0 and can1:
                        j=evar(s,t)
                        variable[v,u]=j
                        present=j in yes
                    else: present=can1
                    if present:
                        h[u]|=1<<v
                        h[v]|=1<<u
            cuts=set()
            # Prefer short clauses: first search obstructions involving
            # exactly three outside vertices, then larger obstructions.
            allv=(1<<n)-1
            base=(1<<10)-1
            visits=0
            timeout=False
            def walk(p,free,no,budget):
                nonlocal visits,timeout
                visits+=1
                if visits%8192==0 and time.monotonic()-start>=seconds:
                    timeout=True
                if timeout:return
                if len(p)==7:
                    if no!=budget or p[0]>p[-1]:return
                    c=[-1-ts[v-10] for v in p if v>=10]
                    for i,j in I.combinations(range(7),2):
                        v,w=sorted((p[i],p[j]))
                        ev=variable.get((v,w))
                        if ev is not None:c.append(-ev if j==i+1 else ev)
                    cuts.add(tuple(sorted(c)))
                    return
                remaining=7-len(p)
                z=h[p[-1]]&free
                if no==budget:z&=base
                if no+remaining==budget:z&=~base
                for w in bits(z):
                    walk(p+(w,),free&~h[p[-1]],no+int(w>=10),budget)
                    if len(cuts)>=160 or timeout:return
            for b in range(3,8):
                for v in range(n):
                    walk((v,),allv^(1<<v),int(v>=10),b)
                    if len(cuts)>=160 or timeout:break
                if cuts or timeout:break
            for c in cuts:sat.add_clause(list(c))
            return len(cuts),timeout

        def mixed(pool):
            added=0
            for c,r in req:
                init=col[r]
                slot=[]
                for v in c:
                    options=[(full^col[w],w) for w in bits(N[v])]
                    options.extend((E[0][t],10+t) for t in bits(col[v]&pool))
                    by={}
                    for ok,i in options:by.setdefault(ok&pool&init,(ok,i))
                    lean=[]
                    for z,(ok,i) in sorted(by.items(),key=lambda kv:kv[0].bit_count()):
                        if all(w&~z for w,_,_ in lean):lean.append((z,ok,i))
                    slot.append(lean)
                slot.sort(key=len)
                tail=[0]*5
                for k in range(3,-1,-1):
                    z=init&pool
                    for w,_,_ in slot[k]:z&=w
                    tail[k]=z|tail[k+1]
                before=added
                def rec(k,rem,glob,neg):
                    nonlocal added
                    if rem&tail[k]:return
                    if not rem:
                        # If stopping early, the remaining cops can pass.
                        # Use all globally possible replies for the moves
                        # fixed so far, not just the current model's types.
                        if neg:
                            sat.add_clause([-1-t for t in set(neg)]+[1+t for t in bits(glob)])
                            added+=1
                        return
                    if k==4:return
                    for w,ok,i in slot[k]:
                        rec(k+1,rem&w,glob&ok,neg if i<10 else neg+(i-10,))
                        if added-before>=10:return
                rec(0,init&pool,init,())
            return added

        while time.monotonic()-start<seconds:
            sat.set_phases([-i-1 for i in range(nt)])
            if not sat.solve():
                print(mask,'CLOSED: simultaneous representatives UNSAT',dict(stats),
                      'edge variables',len(edges),flush=True)
                return
            stats['models']+=1
            yes={v for v in sat.get_model() if v>0}
            ts=[i for i in range(nt) if i+1 in yes]
            pool=sum(1<<i for i in ts)
            ncut=mixed(pool)
            stats['mixed']+=ncut
            if ncut and stats['models']%3:continue
            nrep,timeout=representative_cuts(ts,yes)
            stats['representative cuts']+=nrep
            if timeout:break
            if nrep or ncut:continue

            # Extract a sound conditional conflict from a pool whose
            # projected fixed point loses: any realizing pool must contain
            # a type outside a maximal losing superset of this pool.
            def loses(T):
                L=fixed(T)
                return (any(not z for z in L) or
                        any(not(L[ids[c]]>>oldt[r]&1) for c,r in req))
            if loses(pool):
                T=pool
                for shift in range(5,-1,-1):
                    missing=list(bits(full^T))
                    for j in range(0,len(missing),1<<shift):
                        extra=sum(1<<t for t in missing[j:j+(1<<shift)])
                        if loses(T|extra):T|=extra
                        if time.monotonic()-start>=seconds:break
                    if time.monotonic()-start>=seconds:break
                sat.add_clause([1+t for t in bits(full^T)])
                stats['game core']+=1
                continue
            print(mask,'UNRESOLVED: jointly realizable representative relaxation',
                  'types',len(ts),dict(stats),flush=True)
            return
    print(mask,'UNRESOLVED: budget',dict(stats),'pool',pool.bit_count(),
          'edge variables',len(edges),flush=True)

for m in (31,55,63):
    run(m,79)
```
