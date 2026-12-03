```python
from itertools import combinations as C, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

F = [(0,2,4), (0,3,5), (1,2,5), (1,3,4)]
E = [(u,v) for u in range(6) for v in range(6)
     if u % 3 != v % 3 and max(u,v) >= 3]
core = [(u,v) for u in range(6) for v in range(6) if u//2 != v//2]
inc = [sum(1<<j for j,e in enumerate(E) if u in e) for u in (3,4,5)]
match = [[sum(1<<E.index((v,u) if rev else (u,v)) for u,v in enumerate(p))
          for p in permutations((3,4,5)) if all(u != v%3 for u,v in enumerate(p))]
         for rev in (0,1)]
P = [m for m in range(1<<18) if all((m&a).bit_count() >= 7 for a in inc)
     and all(any(m&a == a for a in side) for side in match)]
assert len(P) == 107

def dels(n):
    return [sum(1<<u for u in s) for j in range(3) for s in C(range(n),j)]

def rows(n, arcs):
    a = [0]*n
    for u,v in arcs:
        a[u] |= 1<<v
    return a

def reach(a,u,live):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

la = [rows(6,(e for j,e in enumerate(E) if m>>j&1)) for m in P]
terminal = [{d:tuple(reach(a,u,63^d)&7 if not d>>u&1 else 0 for u in range(3))
             for d in dels(6)} for a in la]

def solve_host(t):
    n = 6+3*t
    full = (1<<n)-1
    ds = dels(n)
    zs = [F[i]+tuple(range(6+3*i,9+3*i)) for i in range(t)]
    edges = [[(z[u],z[v]) for u,v in E] for z in zs]
    dom = [list(range(107)) for _ in zs]

    # Fixed point: a bypass using only the focal cap and guaranteed
    # terminal paths of the other caps survives every core-arc choice.
    while True:
        comm = []
        for i,z in enumerate(zs):
            maps = []
            for d in ds:
                ld = sum((d>>v&1)<<j for j,v in enumerate(z))
                b = [0]*6
                for u in range(3):
                    r = 7
                    for h in dom[i]:
                        r &= terminal[h][ld][u]
                    b[z[u]] = sum(1<<z[v] for v in range(3) if r>>v&1)
                maps.append(b)
            comm.append(maps)
        nxt = []
        for i,z in enumerate(zs):
            scenarios = set()
            keep = 63 | sum(1<<u for u in z[3:])
            for k,d in enumerate(ds):
                base = [0]*6
                for j in range(t):
                    if i != j:
                        for u in range(6):
                            base[u] |= comm[j][k][u]
                scenarios.add((keep & ~d,tuple(base)))
            good = []
            for h in dom[i]:
                es = [e for j,e in enumerate(edges[i]) if P[h]>>j&1]
                adj = rows(n,es)
                rem = set(es)
                for live,base in scenarios:
                    a = adj.copy()
                    for u in range(6):
                        a[u] |= base[u]
                    for u,v in tuple(rem):
                        if live>>u & live>>v & 1:
                            a[u] ^= 1<<v
                            if not reach(a,u,live)>>v&1:
                                rem.remove((u,v))
                            a[u] ^= 1<<v
                    if not rem:
                        break
                if not rem:
                    good.append(h)
            nxt.append(good)
        print("caps",t,"zero-score domains",list(map(len,nxt)),flush=True)
        if any(not x for x in nxt):
            print("EXCLUDED by fixed point",t,flush=True)
            return
        if nxt == dom:
            break
        dom = nxt

    pool = IDPool()
    cnf = []
    arcs = core+[e for block in edges for e in block]
    var = {e:pool.id(('arc',e)) for e in arcs}
    for i,hs in enumerate(dom):
        ss = []
        for h in hs:
            s = pool.id(('select',i,h))
            ss.append(s)
            for k,e in enumerate(edges[i]):
                cnf.append([-s,var[e] if P[h]>>k&1 else -var[e]])
        cnf.append(ss)
    high = {}
    for u in range(n):
        for j in (0,1):
            ns = [var[e] for e in arcs if e[j]==u]
            b = high[u,j] = pool.id(('degree>3',u,j))
            cnf.extend(list(c) for c in C(ns,len(ns)-2))
            cnf.extend([b]+[-a for a in c] for c in C(ns,4))
            cnf.extend([-b]+list(c) for c in C(ns,len(ns)-3))
        cnf.append([high[u,0],high[u,1]])

    # X,S,Y partition for each heavy arc. No other selected arc goes X->Y.
    for k,(u,v) in enumerate(arcs):
        X = [pool.id(('x',k,w)) for w in range(n)]
        Y = [pool.id(('y',k,w)) for w in range(n)]
        S = [pool.id(('s',k,w)) for w in range(n)]
        for x,y,s in zip(X,Y,S):
            cnf.extend(([x,y,s],[-x,-y],[-x,-s],[-y,-s]))
        cnf.extend(CardEnc.atmost(S,2,vpool=pool).clauses)
        gate = [-var[u,v],-high[u,0],-high[v,1]]
        cnf.extend((gate+[X[u]],gate+[Y[v]]))
        cnf.extend([-X[w],-Y[z],-b] for (w,z),b in var.items() if (w,z)!=(u,v))

    cuts = set()
    rounds = 0
    start = monotonic()
    with Solver(name='g4',bootstrap_with=cnf) as sat:
        while monotonic()-start < 65:
            sat.conf_budget(18000)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                print("UNSAT",t,"vars",pool.top,"initial clauses",len(cnf),
                      "connectivity cuts",len(cuts),"non-strong models",rounds,
                      "time",round(monotonic()-start,2),flush=True)
                # Independent solve on the final static formula, emitting a proof.
                with Solver(name='g3',bootstrap_with=cnf+list(cuts),with_proof=True) as ck:
                    ck.conf_budget(35000)
                    res2 = ck.solve_limited()
                    if res2 is False:
                        pf = ck.get_proof()
                        print("static proof",len(pf),"lines; sha256",
                              sha256('\n'.join(pf).encode()).hexdigest(),flush=True)
                    else:
                        print("static proof rerun status",res2,flush=True)
                return
            pos = {w for w in sat.get_model() if w>0}
            es = [e for e,b in var.items() if b in pos]
            a = rows(n,es)
            rev = rows(n,((v,u) for u,v in es))
            new = set()
            for d in ds:
                live = full^d
                u = (live & -live).bit_length()-1
                for dr,adj in enumerate((a,rev)):
                    x = reach(adj,u,live)
                    y = live^x
                    if y:
                        if dr:
                            x,y = y,x
                        new.add(tuple(b for (w,z),b in var.items()
                                      if x>>w & y>>z & 1))
            if not new:
                print("CANDIDATE",t,"outmasks",a,flush=True)
                for u,v in es:
                    a[u] ^= 1<<v
                    w = next((d for d in ds if not (d>>u&1 or d>>v&1)
                              and not reach(a,u,full^d)>>v&1),None)
                    assert w is not None
                    print(u,v,"cut mask",w)
                    a[u] ^= 1<<v
                return
            assert not new.intersection(cuts)
            for c in sorted(new):
                sat.add_clause(c)
            cuts.update(new)
            rounds += 1
        print("budget reached",t,"models",rounds,"cuts",len(cuts),
              "conflicts",sat.accum_stats()['conflicts'],flush=True)

for t in (3,4):
    solve_host(t)
```
