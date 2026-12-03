```python
from collections import Counter
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Cadical195

# Direct replay: no forest theorem, degree-excess bound, slot assignment,
# shore disjointness, nesting, or assumption about which shore is private.
A, B, T = range(5), range(5,10), range(10,13)
def swap(*pairs):
    g = list(range(10))
    for a,b in pairs:
        g[a],g[b] = g[b],g[a]
    return g
gens = [swap((0,1),(5,6)),swap((2,3)),swap((3,4)),swap((7,8)),swap((8,9))]
def images(c):
    for g in gens:
        yield tuple(sorted((g[p],g[q]) for p,q in c))
    yield tuple(sorted(((q+5)%10,(p+5)%10) for p,q in c))
cases,seen = [],set()
for P in combinations(range(10),3):
    for Q in permutations(range(10),3):
        c = tuple(zip(P,Q))
        if c in seen:
            continue
        seen.add(c)
        pending = [c]
        weight = 0
        while pending:
            u = pending.pop()
            weight += 1
            for v in images(u):
                if v not in seen:
                    seen.add(v)
                    pending.append(v)
        cases.append((c,weight))
assert len(cases)==1929 and len(seen)==86400

def formula(c,require_critical=True):
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(ls):
        if 1 not in ls:
            C.append([l for l in ls if l!=-1])
    def atmost(ls,k):
        k -= ls.count(1)
        ls = [l for l in ls if abs(l)>1]
        if k<0:
            C.append([])
        elif k<len(ls):
            C.extend([[-l for l in ss] for ss in combinations(ls,k+1)])
    def exact(ls,k):
        atmost(ls,k)
        atmost([-l for l in ls],len(ls)-k)

    d = {(0,5):1,(1,6):1}
    for G in (A,B):
        for i in G:
            for j in G:
                if i!=j:
                    d[i,j] = var()
    for b in B:
        for a in A:
            d[b,a] = var()
    for t,(p,q) in zip(T,c):
        d[p,t] = d[t,q] = 1
    for t in T:
        for u in T:
            if t!=u:
                d[t,u] = 1
    for i in range(10):
        exact([l for (u,v),l in d.items() if u==i],3+(i in B))
        exact([l for (u,v),l in d.items() if v==i],3+(i in A))
    core = {(u,v):l for (u,v),l in d.items() if max(u,v)<10}
    for p,q in c:
        core[p,10] = core[10,q] = 1

    # Valid connectivity clauses independent of any minimality condition.
    for G,rev in ((A,False),(B,True)):
        for k in range(2,6):
            for U in combinations(G,k):
                cols = {}
                for j in range(11):
                    if j not in U:
                        cols[j] = [core[e] for i in U
                                   if (e:=((j,i) if rev else (i,j))) in core]
                forced = {j for j,L in cols.items() if 1 in L}
                if len(forced)>=3:
                    continue
                opt = [j for j,L in cols.items() if L and j not in forced]
                k2 = 2-len(forced)
                if len(opt)<=k2:
                    add([])
                else:
                    for st in combinations(opt,k2):
                        add([l for j in opt if j not in st for l in cols[j]])

    if require_critical:
        for b in B:
            for a in A:
                e = d[b,a]
                # If e exists, demand a partition (F,S,W) of the actual
                # closure with b in F, a in W, and no other F->W arc.
                # If e is absent, F=empty, W=all is a valid dummy.
                F,W,S = [0]*13,[0]*13,[]
                F[b],W[b],F[a],W[a] = e,-e,-1,1
                for i in range(13):
                    if i==b or i==a:
                        continue
                    f,w,s = var(),var(),var()
                    F[i],W[i] = f,w
                    S.append(s)
                    add([f,w,s])
                    add([-f,-w])
                    add([-f,-s])
                    add([-w,-s])
                    add([-f,e])
                atmost(S,2)
                for (u,v),l in d.items():
                    if (u,v)!=(b,a):
                        add([-F[u],-l,-W[v]])
    return C,core,d

def alive_masks(n):
    return [((1<<n)-1)^sum(1<<v for v in S)
            for k in range(3) for S in combinations(range(n),k)]
alive = {n:alive_masks(n) for n in (11,13,43)}
def badcuts(n,edges):
    rows = [0]*n
    for u,v in edges:
        rows[u] |= 1<<v
    bad = set()
    for live in alive[n]:
        for x in range(n):
            if not (live>>x)&1:
                continue
            got = todo = 1<<x
            while todo:
                bit = todo&-todo
                todo -= bit
                more = rows[bit.bit_length()-1]&live&~got
                got |= more
                todo |= more
            if got!=live:
                bad.add((got,live^got))
    return bad

def run(c,budget,critical=True):
    C,core,d = formula(c,critical)
    with Cadical195(bootstrap_with=C) as sol:
        for rnd in range(50):
            sol.conf_budget(budget)
            ok = sol.solve_limited()
            if ok is None:
                return "budget",rnd
            if not ok:
                return "UNSAT",rnd
            pos = {v for v in sol.get_model() if v>0}
            bad = set()
            for n,arc in ((11,core),(13,d)):
                E = [e for e,l in arc.items() if l in pos]
                for F,W in badcuts(n,E):
                    cl = frozenset(l for (u,v),l in arc.items()
                                   if (F>>u)&1 and (W>>v)&1)
                    assert 1 not in cl
                    bad.add(cl)
            if not bad:
                return "PASS",[e for e,l in d.items() if l in pos]
            for cl in bad:
                sol.add_clause(list(cl))
        return "roundlimit",50

def glued(E):
    H = set()
    for j in range(4):
        def idx(x):
            return x-10 if x>=10 else 3+10*j+x
        for u,v in E:
            if u>=10 and v>=10:
                continue
            x,y = idx(u),idx(v)
            H.add((x,y) if j<2 else (y,x))
    return H

def control(E):
    h = [(b,a) for b in B for a in A if (b,a) in E]
    critical = [e for e in h if badcuts(13,set(E)-{e})]
    rows = [sum(1<<v for u,v in E if u==i) for i in range(13)]
    return rows,len(h),critical

pending = [i for i,(c,w) in enumerate(cases)
           if any(p in (2,3,4) for p,q in c) and any(q in (7,8,9) for p,q in c)]
assert len(pending)==653
start = monotonic()
for i in pending[:25]:
    c,_ = cases[i]
    s,E = run(c,2000,False)
    if s=="PASS":
        print("Positive control (criticality disabled): orbit",i,"contacts",c,
              "closure rows, heavy count, critical heavy arcs",control(E),flush=True)
        break

hist,rounds = Counter(),Counter()
weight = 0
for budget in (250,1800,12000,60000):
    rem = []
    for j,i in enumerate(pending):
        if monotonic()-start>235:
            rem.extend(pending[j:])
            break
        c,w = cases[i]
        outcome,r = run(c,budget)
        if outcome=="UNSAT":
            hist[(sum(q<5 for p,q in c),sum(p>=5 for p,q in c))] += 1
            weight += w
            rounds[r] += 1
        elif outcome=="PASS":
            H = glued(r)
            bad = badcuts(43,H)
            removable = [e for e in sorted(H) if not badcuts(43,H-{e})]
            print("PASS orbit",i,"contacts",c,"closure",control(r),
                  "glued arcs",len(H),"bad cuts",len(bad),"removable",removable,flush=True)
            raise SystemExit
        else:
            rem.append(i)
    pending = rem
    print("direct cut encoding: budget",budget,"UNSAT orbits",sum(hist.values()),
          "UNSAT labeled",weight,"remaining",len(pending),
          "elapsed",round(monotonic()-start,1),flush=True)
    if not pending or monotonic()-start>235:
        break
print("UNSAT by actual contact counts",sorted(hist.items()),"lazy rounds",dict(rounds))
print("unresolved indices",pending)
```
