```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def reach(rows, u, live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = rows[b.bit_length()-1] & live & ~seen
        todo |= fresh
        seen |= fresh
    return seen

def search(x,y,p,deadline):
    start = monotonic()
    n = 1+x+y+p
    V = tuple(range(n))
    X = V[1:1+x]
    Y = V[1+x:1+x+y]
    Z = V[1+x+y:]
    T, C = Y+Z, X+Z
    E = tuple((u,v) for u in T for v in C if u != v)
    ix = {e:i for i,e in enumerate(E)}
    hot = set(E)
    free = {(u,v) for u in V for v in V if u != v and (u,v) not in hot}
    ids = lambda u,v: n*u+v+1
    full = (1<<n)-1
    row = [[ids(u,v) for v in V if (u,v) in free] for u in V]
    col = [[ids(u,v) for u in V if (u,v) in free] for v in V]
    od = [4 if u in T else 3 for u in V]
    idg = [4 if v in C else 3 for v in V]
    dels = [sum(1<<u for u in s) for k in range(3) for s in combinations(V,k)]
    actions = []
    for a,b,c in product(permutations(X),permutations(Y),permutations(Z)):
        t = (0,)+a+b+c
        actions.append((t,[1<<ix[t[u],t[v]] for u,v in E]))

    # Bit j indexes a directed cut with exactly two deleted vertices.
    # Record degree feasibility of forbidding every free arc across that cut.
    crossing = [0]*len(E)
    rowok = [[0]*(len(C)+1) for _ in V]
    colok = [[0]*(len(T)+1) for _ in V]
    rects = []
    for S in dels:
        if S.bit_count()!=2:
            continue
        live = full ^ S
        A = (live-1)&live
        while A:
            B = live ^ A
            if min(A.bit_count(),B.bit_count()) >= 2:
                bit = 1<<len(rects)
                f = []
                rd,cd = [len(z) for z in row],[len(z) for z in col]
                for u,v in product(bits(A),bits(B)):
                    if (u,v) in hot:
                        crossing[ix[u,v]] |= bit
                    else:
                        f.append(ids(u,v))
                        rd[u] -= 1
                        cd[v] -= 1
                rects.append(tuple(f))
                for u in V:
                    # Store only the smallest sufficient heavy degree for now.
                    d = max(0,od[u]-rd[u])
                    if d < len(rowok[u]):
                        rowok[u][d] |= bit
                    d = max(0,idg[u]-cd[u])
                    if d < len(colok[u]):
                        colok[u][d] |= bit
            A = (A-1)&live
    for table in (rowok,colok):
        for r in table:
            for d in range(1,len(r)):
                r[d] |= r[d-1]
    ALL = (1<<len(rects))-1
    done = bytearray(1<<len(E))
    fmin = max(sum(max(0,3-len(C)+(u in C)) for u in (0,)+X),
               sum(max(0,3-len(T)+(v in T)) for v in (0,)+Y),
               2-p)
    hmin = max(0,max(x,y)+4*p-3+fmin)
    hmax = len(T)+len(C)-1
    stats,hist = Counter(),Counter()
    sample = []

    def result(status):
        print("PROFILE", (n,x,y,p), "h_range",(hmin,hmax),status,
              dict(stats),"deficits",dict(sorted(hist.items())),
              "seconds",round(monotonic()-start,2),flush=True)
        print("SEEDS", (n,x,y,p), sorted(sample)[:32],flush=True)

    for h in range(hmin,hmax+1):
        for es in combinations(range(len(E)),h):
            if monotonic()>deadline:
                result("TIME_LIMIT")
                return
            core = sum(1<<i for i in es)
            if done[core]:
                continue
            for t,img in actions:
                done[sum(img[i] for i in es)] = 1
            parent = list(range(2*n))
            def root(i):
                while parent[i]!=i:
                    i=parent[i]
                return i
            rd,cd = [0]*n,[0]*n
            for i in es:
                u,v = E[i]
                a,b = root(u),root(n+v)
                if a==b:
                    break
                parent[a]=b
                rd[u]+=1
                cd[v]+=1
            else:
                stats["forests"]+=1
                if any(rd[u]+len(row[u])<od[u] or cd[u]+len(col[u])<idg[u] for u in V):
                    continue
                good = ALL
                for u in V:
                    good &= rowok[u][rd[u]] & colok[u][cd[u]]
                pref=[good]
                for i in es:
                    pref.append(pref[-1] & ~crossing[i])
                suffix = good
                opts = []
                for j in reversed(range(h)):
                    i=es[j]
                    w=pref[j] & crossing[i] & suffix
                    if not w:
                        break
                    opts.append(w)
                    suffix &= ~crossing[i]
                else:
                    stats["witness_feasible"]+=1
                    cnf=[]
                    def degree(vs,k,exact):
                        if k>0:
                            cnf.extend(map(list,combinations(vs,len(vs)-k+1)))
                        if exact:
                            cnf.extend([-a for a in c] for c in combinations(vs,k+1))
                    for u in V:
                        degree(row[u],od[u]-rd[u],u not in T)
                        degree(col[u],idg[u]-cd[u],u not in C)
                    cnf.extend(set(rects[j] for j in bits(pref[-1])))
                    aux=n*n
                    for w in opts:
                        select=[]
                        for f in sorted(set(rects[j] for j in bits(w))):
                            aux+=1
                            select.append(aux)
                            cnf.extend([-aux,-e] for e in f)
                        cnf.append(select)
                    fixed={E[i] for i in es}
                    with Glucose4(bootstrap_with=cnf) as sat:
                        while monotonic()<deadline:
                            sat.conf_budget(3000)
                            r=sat.solve_limited()
                            if r is None:
                                continue
                            if not r:
                                stats["SAT_exhausted"]+=1
                                break
                            pos=set(k for k in sat.get_model() if k>0)
                            arcs=fixed|{e for e in free if ids(*e) in pos}
                            rows=tuple(sum(1<<v for v in V if (u,v) in arcs) for u in V)
                            for u in V:
                                do,di=rows[u].bit_count(),sum((a>>u)&1 for a in rows)
                                assert (do>=4 if u in T else do==3)
                                assert (di>=4 if u in C else di==3)
                            for S in dels:
                                live=full^S
                                assert all(reach(rows,u,live)==live for u in bits(live))
                            bad=0
                            for u,v in arcs:
                                d=list(rows)
                                d[u]^=1<<v
                                ws=[S for S in dels if not S&((1<<u)|(1<<v))
                                    and not reach(d,u,full^S)&(1<<v)]
                                assert ws
                                bad+=int((u,v) in fixed and all(S&1 for S in ws))
                            hist[bad]+=1
                            stats["verified_nonisomorphic"]+=1
                            sample.append((bad,rows))
                            sample=sorted(sample)[:32]
                            if stats["verified_nonisomorphic"]>=96:
                                result("SAMPLE_LIMIT")
                                return
                            for t,img in actions:
                                if sum(img[i] for i in es)==core:
                                    # A strict supergraph of a verified seed is not minimal.
                                    sat.add_clause([-ids(t[u],t[v]) for u,v in arcs-fixed])
                        else:
                            result("TIME_LIMIT")
                            return
    result("EXHAUSTIVE_UP_TO_REVERSAL")

t0=monotonic()
for x,y,p in [(3,3,0),(3,5,0),(4,4,0),(3,4,1),(3,3,2)]:
    if monotonic()-t0<265:
        search(x,y,p,t0+278)
```
