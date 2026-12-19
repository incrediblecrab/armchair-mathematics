```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from threading import Timer
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver

F = [(0,2,4),(0,3,5),(1,2,5),(1,3,4)]
E = [(u,v) for u in range(6) for v in range(6)
     if u%3 != v%3 and max(u,v)>=3]
core = [(u,v) for u in range(6) for v in range(6) if u//2 != v//2]
inc = [sum(1<<j for j,e in enumerate(E) if u in e) for u in (3,4,5)]
match = [[sum(1<<E.index((v,u) if rev else (u,v)) for u,v in enumerate(p))
          for p in permutations((3,4,5)) if all(u!=v%3 for u,v in enumerate(p))]
         for rev in (0,1)]
P = [m for m in range(1<<18) if all((m&a).bit_count()>=7 for a in inc)
     and all(any(m&a==a for a in side) for side in match)]
assert len(P)==107
pi = {m:i for i,m in enumerate(P)}
best = {
    3:[1408,24600,4416,2067,198,12804,388,336,193,3112,2593,1545,24580,20512,12294],
    4:[1408,90128,16704,133633,32960,5636,388,336,193,3104,2561,1545,
       24612,20514,12292,196632,163858,98314]
}

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def crossing(es,x,y):
    return sum(1<<j for j,(u,v) in enumerate(es) if x>>u & y>>v & 1)

def reach(a,u,live):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def reduced(coll):
    out = []
    for c in sorted(coll,key=lambda m:(m.bit_count(),m)):
        if not any((d&c)==d for d in out):
            out.append(c)
    return out

localmin = np.full((64,64),19,dtype=np.uint8)
sole = {}
for s in range(64):
    for x in range(64):
        if x&s:
            continue
        c = crossing(E,x,63^(s|x))
        options = {c&p for p in P}
        localmin[s,x] = min(o.bit_count() for o in options)
        sole[s,x] = sum(o for o in options if o.bit_count()==1)

def verify(t,arcs):
    a = best[t].copy()
    n = len(a)
    full = (1<<n)-1
    assert {(u,v) for u,r in enumerate(a) for v in bits(r)} <= set(arcs)
    rev = [sum((r>>v&1)<<u for u,r in enumerate(a)) for v in range(n)]
    deg = [(r.bit_count(),s.bit_count()) for r,s in zip(a,rev)]
    assert all(min(p)>=3 and p!=(3,3) for p in deg)
    ds = [sum(1<<i for i in c) for sz in range(3) for c in combinations(range(n),sz)]
    for s in ds:
        live = full^s
        root = next(bits(live))
        assert reach(a,root,live)==live and reach(rev,root,live)==live
    dispensable,critical_heavy = [],[]
    for j,(u,v) in enumerate(arcs):
        if not a[u]>>v&1:
            continue
        a[u] ^= 1<<v
        witnesses = [tuple(bits(s)) for s in ds if s>>u&1==0 and s>>v&1==0
                     and not reach(a,u,full^s)>>v&1]
        a[u] ^= 1<<v
        heavy = deg[u][0]>3 and deg[v][1]>3
        if not witnesses:
            assert heavy
            dispensable.append(j)
        elif heavy:
            critical_heavy.append(((u,v),witnesses))
    print("upper certificate",t,"arcs",sum(r.bit_count() for r in a),
          "deletion sets",len(ds),"dispensable [core,caps]",
          [sum(j<24 for j in dispensable)]+[
              sum(24+18*i<=j<42+18*i for j in dispensable) for i in range(t)],
          "critical heavy arcs with ALL witnessing deletions",critical_heavy,flush=True)
    return len(dispensable)

def certify(t):
    start = monotonic()
    n = 6+3*t
    full = (1<<n)-1
    zs = [F[i]+tuple(range(6+3*i,9+3*i)) for i in range(t)]
    arcs = core+[(z[u],z[v]) for z in zs for u,v in E]
    ub = verify(t,arcs)
    nbr = [sum(1<<v for u,v in arcs if u==w) for w in range(n)]

    # Enumerate *all* ordered partitions with two deleted vertices.
    # An absent crossing or deletion of a heavy sole crossing leaves all
    # semidegrees at least three, giving the host-neighbor capacity filter.
    allx = np.arange(1<<n,dtype=np.uint32)
    project = [sum(((allx>>v)&1)<<j for j,v in enumerate(z)).astype(np.uint8)
               for z in zs]
    con = set()
    wit = [set() for e in arcs]
    total = retained = 0
    for a,b in combinations(range(n),2):
        s = (1<<a)|(1<<b)
        xx = allx[(allx&s)==0][1:-1]
        total += len(xx)
        ls = [int(g[s]) for g in project]
        lower = sum(localmin[d,g[xx]] for d,g in zip(ls,project))
        for raw in xx[lower<=1]:
            x = int(raw)
            y = full^(s|x)
            if (any((nbr[u]&~y).bit_count()<3 for u in bits(x)) or
                any((nbr[v]&~x).bit_count()<3 for v in bits(y))):
                continue
            retained += 1
            c = crossing(arcs,x,y)
            lx = [int(g[x]) for g in project]
            costs = [int(localmin[d,f]) for d,f in zip(ls,lx)]
            cost = sum(costs)
            if cost==0:
                con.add(c)
            possible = c&((1<<24)-1) if cost==0 else 0
            for i,(d,f) in enumerate(zip(ls,lx)):
                if cost-costs[i]==0:
                    possible |= sole[d,f]<<(24+18*i)
            assert not possible&~c
            for j in bits(possible):
                wit[j].add(c^(1<<j))
    assert total == n*(n-1)//2*((1<<(n-2))-2)
    con = reduced(con)
    wit = [reduced(w) for w in wit]
    print("cuts",t,"all ordered partitions",total,"retained",retained,
          "nondominated connectivity clauses",len(con),"heavy options",sum(map(len,wit)),
          flush=True)

    # Every orbit has a member realizing its smallest attainable focal
    # pattern at cap 0. Enumerate core permutations instead of assuming
    # which cap symmetries extend to the host.
    faces = {frozenset(f) for f in F[:t]}
    maps = [[] for _ in zs]
    for g in permutations(range(6)):
        if any(g[w^1]!=(g[w]^1) for w in range(6)):
            continue
        images = [frozenset(g[w] for w in f) for f in F[:t]]
        if set(images)!=faces:
            continue
        i = images.index(frozenset(F[0]))
        axis = [F[0].index(g[w]) for w in F[i]]
        h = [axis[w%3]+3*(w//3) for w in range(6)]
        for rev in (0,1):
            maps[i].append([E.index((h[v],h[u]) if rev else (h[u],h[v])) for u,v in E])
    least = [[min(pi[sum(1<<g[j] for j in bits(p))] for g in group) for p in P]
             for group in maps]
    reps = [i for i in range(107) if least[0][i]==i]
    pool = IDPool()
    av = [pool.id(('arc',j)) for j in range(len(arcs))]
    cnf = [[av[j] for j in bits(c)] for c in con]
    ss = []
    for i in range(t):
        hs = reps if i==0 else range(107)
        sels = {h:pool.id(('pattern',i,h)) for h in hs}
        ss.append(sels)
        cnf.append(list(sels.values()))
        for h,b in sels.items():
            for j in range(18):
                v = av[24+18*i+j]
                cnf.append([-b,v if P[h]>>j&1 else -v])
            if i:
                cnf.append([-b]+[v for r,v in ss[0].items() if r<=least[i][h]])
    high = {}
    for u in range(n):
        for d in (0,1):
            vs = [v for e,v in zip(arcs,av) if e[d]==u]
            b = high[u,d] = pool.id(('high',u,d))
            cnf.extend(list(c) for c in combinations(vs,len(vs)-2))
            cnf.extend([b]+[-a for a in c] for c in combinations(vs,4))
            cnf.extend([-b]+list(c) for c in combinations(vs,len(vs)-3))
        cnf.append([high[u,0],high[u,1]])
    absent = {}
    pay = []
    for j,(u,v) in enumerate(arcs):
        b = pool.id(('pay',j))
        pay.append(b)
        clause = [-av[j],-high[u,0],-high[v,1],b]
        for m in wit[j]:
            if m not in absent:
                z = absent[m] = pool.id(('absent',m))
                cnf.extend([-z,-av[k]] for k in bits(m))
            clause.append(absent[m])
        cnf.append(clause)
    k = ub-1
    with ITotalizer(lits=pay,ubound=k,top_id=pool.top) as tot:
        cnf.extend(tot.cnf.clauses)
        cnf.append([-tot.rhs[k]])
    def digest(lines):
        h = sha256()
        for line in lines:
            h.update(line.encode('ascii')+b'\n')
        return h.hexdigest()
    fhash = digest(' '.join(map(str,c))+' 0' if c else '0' for c in cnf)
    print("lower bound instance",t,"score <=",k,"focal representatives",len(reps),
          "clauses",len(cnf),"clause-stream sha256",fhash,flush=True)
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as sat:
        timer = Timer(83,sat.interrupt)
        timer.start()
        try:
            res = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if res is not False:
            print("lower bound proof not obtained",t,res,flush=True)
            return
        proof = sat.get_proof()
    added = 0
    empty = False
    with Solver(name='m22',bootstrap_with=cnf) as check:
        for i,line in enumerate(proof):
            if line.startswith('d'):
                continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            ok,_ = check.propagate(assumptions=[-v for v in c])
            assert not ok, ("not RUP",t,i)
            check.add_clause(c)
            added += 1
            if not c:
                empty = True
                break
    assert empty
    print("EXACT MINIMUM",t,ub,"independently checked RUP additions",added,
          "proof-stream sha256",digest(proof),"seconds",round(monotonic()-start,2),
          flush=True)

for t in (3,4):
    certify(t)
```
