```python
from itertools import combinations as C, permutations, product
from time import monotonic
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver

F = [(0,2,4),(0,3,5),(1,2,5),(1,3,4)]
E = [(u,v) for u in range(6) for v in range(6)
     if u%3 != v%3 and max(u,v)>=3]
core = [(u,v) for u in range(6) for v in range(6) if u//2 != v//2]
inc = [sum(1<<j for j,e in enumerate(E) if u in e) for u in (3,4,5)]
M = [[sum(1<<E.index((v,u) if rev else (u,v)) for u,v in enumerate(p))
      for p in permutations((3,4,5)) if all(u!=v%3 for u,v in enumerate(p))]
     for rev in (0,1)]
P = [m for m in range(1<<18) if all((m&a).bit_count()>=7 for a in inc)
     and all(any(m&a==a for a in side) for side in M)]
assert len(P)==107
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cross(es,x,y):
    return sum(1<<j for j,(u,v) in enumerate(es) if x>>u & y>>v & 1)

# For each partition of one cap, tabulate whether zero or exactly one
# selected crossing is possible, and which arc can be that sole crossing.
opt = {}
for s in range(64):
    if s.bit_count()>2:
        continue
    for f in range(8):
        if f&s:
            continue
        a = []
        for inner in range(8):
            x = f | (inner<<3)
            if x&s:
                continue
            c = cross(E,x,63^(s|x))
            pc = {p&c for p in P}
            if 0 in pc:
                a.append((inner,c,0,c))
            else:
                z = sum(b for b in pc if b.bit_count()==1)
                if z:
                    a.append((inner,c,1,z))
        opt[s,f] = a

def minimal(coll):
    out = []
    for c in sorted(coll,key=lambda m:(m.bit_count(),m)):
        if not any((d&c)==d for d in out):
            out.append(c)
    return out

def reach(a,u,live):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        todo ^= b
        add = a[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

samples = {
    3:[3456,8232,20562,560,194,5128,404,273,197,3112,2561,1545,24608,20514,12294],
    4:[3464,221192,20800,133632,98432,8709,404,336,193,3104,2593,1544,24612,20482,12294,196632,163856,98306]
}
def run(t,seconds):
    start = monotonic()
    n = 6+3*t
    full = (1<<n)-1
    zs = [F[i]+tuple(range(6+3*i,9+3*i)) for i in range(t)]
    arcs = core+[(z[u],z[v]) for z in zs for u,v in E]
    L = len(arcs)
    nbr = [sum(1<<v for u,v in arcs if u==w) for w in range(n)]
    ds = [sum(1<<w for w in s) for s in C(range(n),2)]
    cc = {(x,y):cross(core,x,y) for x in range(64) for y in range(64) if not x&y}
    con = set()
    wit = [set() for e in arcs]
    feasible = 0
    for s in ds:
        ss = [sum((s>>w&1)<<j for j,w in enumerate(z)) for z in zs]
        for f in range(64):
            if f&s:
                continue
            fs = [sum((f>>w&1)<<j for j,w in enumerate(z[:3])) for z in zs]
            c0 = cc[f,63&~(f|s)]
            for choice in product(*(opt[d,g] for d,g in zip(ss,fs))):
                cost = sum(a[2] for a in choice)
                if cost>1:
                    continue
                x = f | sum(a[0]<<(6+3*i) for i,a in enumerate(choice))
                y = full^(s|x)
                if not x or not y:
                    continue
                # With no crossing, a degree below 3 rules out disconnection.
                # Repair by a sole crossing could only make that arc light.
                if (any((nbr[u]&~y).bit_count()<3 for u in bits(x)) or
                    any((nbr[v]&~x).bit_count()<3 for v in bits(y))):
                    continue
                c = c0 | sum(a[1]<<(24+18*i) for i,a in enumerate(choice))
                if cost:
                    cand = next(a[3]<<(24+18*i) for i,a in enumerate(choice) if a[2])
                else:
                    con.add(c)
                    cand = c
                for j in bits(cand):
                    wit[j].add(c^(1<<j))
                feasible += 1
    con = minimal(con)
    wit = [minimal(a) for a in wit]

    pool = IDPool()
    av = [pool.id(('a',e)) for e in arcs]
    cnf = [[av[j] for j in bits(c)] for c in con]
    sel = []
    for i in range(t):
        sels = [pool.id(('p',i,h)) for h in range(107)]
        sel.append(sels)
        cnf.append(sels)
        for h,p in enumerate(P):
            for j in range(18):
                a = av[24+18*i+j]
                cnf.append([-sels[h],a if p>>j&1 else -a])

    # Pick a representative: the first cap's numerical pattern is minimal
    # among all patterns movable there by host symmetries and arc reversal.
    ge = [pool.id(('ge',h)) for h in range(108)]
    for h in range(107):
        cnf.extend(([-ge[h+1],ge[h]],[-sel[0][h],ge[h]],[-sel[0][h],-ge[h+1]]))
    pidx = {p:i for i,p in enumerate(P)}
    for i in range(t):
        maps = []
        for perm in permutations(range(3)):
            for flip in (0,3,5,6):
                g = {w:2*perm[w//2]+((w%2)^(flip>>perm[w//2]&1)) for w in range(6)}
                images = [tuple(sorted(g[w] for w in f)) for f in F[:t]]
                if set(images)!=set(F[:t]) or images[i]!=F[0]:
                    continue
                localg = [perm[w%3]+3*(w//3) for w in range(6)]
                for rev in (False,True):
                    maps.append([E.index((localg[v],localg[u]) if rev else
                                         (localg[u],localg[v])) for u,v in E])
        for h,p in enumerate(P):
            r = min(pidx[sum(1<<g[j] for j in bits(p))] for g in maps)
            cnf.append([-sel[i][h],-ge[r+1]])

    high = {}
    for u in range(n):
        for d in (0,1):
            vs = [a for e,a in zip(arcs,av) if e[d]==u]
            b = high[u,d] = pool.id(('hi',u,d))
            cnf.extend(list(c) for c in C(vs,len(vs)-2))
            cnf.extend([b]+[-a for a in c] for c in C(vs,4))
            cnf.extend([-b]+list(c) for c in C(vs,len(vs)-3))
        cnf.append([high[u,0],high[u,1]])
    absent = {}
    pay = []
    for j,(u,v) in enumerate(arcs):
        b = pool.id(('pay',j))
        pay.append(b)
        clause = [-av[j],-high[u,0],-high[v,1],b]
        for m in wit[j]:
            if m not in absent:
                s = absent[m] = pool.id(('absent',m))
                cnf.extend([-s,-av[k]] for k in bits(m))
            clause.append(absent[m])
        cnf.append(clause)

    def verify(a):
        rev = [sum((r>>v&1)<<u for u,r in enumerate(a)) for v in range(n)]
        deg = [(r.bit_count(),s.bit_count()) for r,s in zip(a,rev)]
        assert all(min(p)>=3 and p!=(3,3) for p in deg)
        bad = []
        all_d = [0]+[1<<w for w in range(n)]+ds
        for d in all_d:
            live = full^d
            root = (live&-live).bit_length()-1
            assert reach(a,root,live)==live and reach(rev,root,live)==live
        heavy = 0
        for j,(u,v) in enumerate(arcs):
            if a[u]>>v&1 and deg[u][0]>3 and deg[v][1]>3:
                heavy += 1
                a[u] ^= 1<<v
                if all(d>>u&1 or d>>v&1 or reach(a,u,full^d)>>v&1 for d in all_d):
                    bad.append(j)
                a[u] ^= 1<<v
        return len(bad),heavy,[sum(j<24 for j in bad)]+[
            sum(24+18*i<=j<42+18*i for j in bad) for i in range(t)]
    hi = verify(samples[t])[0]
    lo = 0
    tot = ITotalizer(lits=pay,ubound=hi,top_id=pool.top)
    cnf.extend(tot.cnf.clauses)
    print("caps",t,"feasible partitions",feasible,"nondominated connectivity clauses",
          len(con),"heavy witness options",sum(map(len,wit)),"distinct absence masks",
          len(absent),"CNF clauses",len(cnf),"preparation seconds",round(monotonic()-start,2),
          flush=True)
    best = samples[t]
    tried = set()
    with Solver(name='g4',bootstrap_with=cnf) as sat:
        while lo<hi and monotonic()-start<seconds:
            mid = (lo+hi-1)/2
            opts = [b for b in range(lo,hi) if b not in tried]
            if not opts:
                tried.clear()
                opts = list(range(lo,hi))
            k = min(opts,key=lambda b:(abs(b-mid),b))
            tried.add(k)
            end = min(start+seconds,monotonic()+14)
            res = None
            before = sat.accum_stats()['conflicts']
            while res is None and monotonic()<end:
                sat.conf_budget(1800)
                res = sat.solve_limited(assumptions=[-tot.rhs[k]])
            if res is False:
                lo = k+1
            if res is True:
                pos = set(sat.get_model())
                a = [0]*n
                for (u,v),b in zip(arcs,av):
                    if b in pos:
                        a[u] |= 1<<v
                score = verify(a)
                assert score[0]<=k
                hi = score[0]
                best = a
            print("caps",t,"bound",k,"SAT?",res,"interval",(lo,hi),"conflicts",
                  sat.accum_stats()['conflicts']-before,flush=True)
    print("caps",t,"final interval",(lo,hi),"best (dispensable,heavy,distribution)",
          verify(best),"outmasks",best,flush=True)
    tot.delete()

for t in (3,4):
    run(t,115)
```
