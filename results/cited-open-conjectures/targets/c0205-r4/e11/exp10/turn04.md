```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m>>v&1]
R = {u for u,m in enumerate(base) if m.bit_count()>4}
C = {v for v in range(14) if sum(m>>v&1 for m in base)>4}
out = [[e for e in E if e[0]==u] for u in range(14)]
priority = [(10,4),(7,0),(7,1),(8,0),(8,2),(9,1),(10,2),
            (12,4),(11,5),(13,5),(9,3),(11,3),(12,6)]
assert set(priority)=={e for e in E if e[0] in R and e[1] in C}

def reach(a,root,keep):
    got = todo = 1<<root
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & keep & ~got
        todo = (todo^b)|new
        got |= new
    return got

def check(a):
    N = len(a)
    rev = [sum((m>>v&1)<<u for u,m in enumerate(a)) for v in range(N)]
    count = 0
    for d in range(4):
        for S in combinations(range(N),d):
            keep = ((1<<N)-1) ^ sum(1<<v for v in S)
            root = (keep&-keep).bit_length()-1
            count += 1
            x = reach(a,root,keep)
            if x!=keep: return count,(x,S,keep^x)
            y = reach(rev,root,keep)
            if y!=keep: return count,(keep^y,S,y)
    return count,None

basechecks,basefail = check(base)
print("base deletion checks",basechecks,"first failure",basefail,flush=True)
# If the base is strongly 4-connected, a witness cannot have a full
# fiber on each shore: four disjoint base paths lift to eight paths
# disjoint off those two fibers. A head swap removes only two arcs;
# deleting the tested copy and at most three vertices destroys at most
# four further paths. No packing assumption is used in this argument.

def layer(u,w):
    par = list(range(14))
    def root(v):
        while v!=par[v]: v = par[v]
        return v
    if u>=0: par[w] = u
    zero = set()
    for e in priority:
        x,y = map(root,e)
        if x!=y: zero.add(e); par[y]=x
    assert len(zero)==(12 if u>=0 else 13)
    pool = IDPool()
    var = pool.id
    sign = {e:var() for e in E if e not in zero}
    f = Solver(name="cadical195")
    add = f.add_clause
    select = {}
    if u>=0:
        for t in (u,w):
            opts = [var() for e in out[t]]
            select.update(zip(out[t],opts))
            add(opts)
            for x,y in combinations(opts,2): add([-x,-y])

    conj = {}
    def both(x,y):
        if not x or not y: return x or y
        key = tuple(sorted((x,y)))
        if key not in conj:
            p = conj[key] = var()
            add([-p,x]); add([-p,y]); add([p,-x,-y])
        return conj[key]
    slots, tags = [],[]
    occupy = defaultdict(list)
    for e in E:
        t,h = e
        j = sign.get(e,0)
        for s in (0,1):
            tails = [(t+14*s,0)]
            if not s and e in select:
                tails = [(t,-select[e]),(w if t==u else u,select[e])]
            heads = [(h+14*s,-j),(h+14*(1-s),j)] if j else [(h+14*s,0)]
            alts = []
            for T,x in tails:
                for A,y in heads:
                    p = both(x,y)
                    alts.append((T,A,p))
                    if T==A: add([-p] if p else [])
                    for q,idx in occupy[T,A]:
                        if idx!=len(slots): add([-z for z in (p,q) if z])
                    occupy[T,A].append((p,len(slots)))
            slots.append(alts)
            tags.append((e,s))

    def heavy(t,h): return t%14 in R and h%14 in C
    tests = [i for i,alts in enumerate(slots) if any(heavy(t,h) for t,h,_ in alts)]
    # Consecutive edges of the heavy path share alternately a head and a tail.
    path = [(12,6),(12,4),(10,4),(10,2),(8,2),(8,0),(7,0),
            (7,1),(9,1),(9,3),(11,3),(11,5),(13,5)]
    tests.sort(key=lambda i:(path.index(tags[i][0]) if tags[i][0] in path else 13,
                             -tags[i][1],tags[i][0]))
    witness = {}
    heads = defaultdict(list)
    tails = defaultdict(list)

    def cut(i):
        X,Y,S = ([var() for _ in range(28)] for _ in range(3))
        witness[i]=S
        f.append_formula(CardEnc.atmost(S,3,vpool=pool,encoding=EncType.seqcounter).clauses)
        for x,y,z in zip(X,Y,S):
            add([x,y,z]); add([-x,-y]); add([-x,-z]); add([-y,-z])
        for k,alts in enumerate(slots):
            for t,h,p in alts:
                guard = [-p] if p else []
                if k!=i:
                    add(guard+[-X[t],-Y[h]])
                elif heavy(t,h):
                    add(guard+[X[t]]); add(guard+[Y[h]])
                    # Lemma 2.1: only impose disjointness when both
                    # actual copies are heavy and the actual endpoints match.
                    for old,q,B in heads[h]:
                        if old!=i:
                            g = guard+([-q] if q else [])
                            for v in range(28): add(g+[-X[v],-B[v]])
                    for old,q,B in tails[t]:
                        if old!=i:
                            g = guard+([-q] if q else [])
                            for v in range(28): add(g+[-Y[v],-B[v]])
                    heads[h].append((i,p,X))
                    tails[t].append((i,p,Y))
        # Sign-independent consequences of the two-sheet matching on
        # any intact base arc. No restriction is imposed when it is switched.
        xx = [both(X[v],X[14+v]) for v in range(14)]
        yy = [both(Y[v],Y[14+v]) for v in range(14)]
        if basefail is None:
            mode = var()
            for v in range(14):
                add([-xx[v],mode]); add([-yy[v],-mode])
        for e in E:
            if e==tags[i][0]: continue
            t,h = e
            g = [select[e]] if e in select else []
            for s in (0,14):
                add(g+[-xx[t],-Y[h+s]])
                add(g+[-X[t+s],-yy[h]])

    def solve(n):
        f.conf_budget(n)
        return f.solve_limited()
    ce = 0
    try:
        for pos,i in enumerate(tests,1):
            cut(i)
            if pos not in (8,16,24,len(tests)): continue
            res = solve(1200 if pos<len(tests) else 32000)
            if res is False: return "excluded",pos,ce
        while res is True:
            model = set(f.get_model())
            bits = sum(1<<j for j,e in enumerate(E) if sign.get(e,0) in model)
            a,b = (next(e for e in out[t] if select[e] in model) for t in (u,w)) if u>=0 else (None,None)
            adj = [0]*28
            edges = []
            for i,(e,s) in enumerate(tags):
                t,h = e
                T = ((b[0] if e==a else a[0] if e==b else t) if not s else t+14)
                A = h+14*(s^(bits>>E.index(e)&1))
                assert [(v,z) for v,z,p in slots[i] if not p or p in model]==[(T,A)]
                assert T!=A and not adj[T]>>A&1
                adj[T] |= 1<<A
                edges.append((T,A))
            cuts = []
            for i,(t,h) in enumerate(edges):
                if not heavy(t,h): continue
                S = tuple(v for v,p in enumerate(witness[i]) if p in model)
                row = adj.copy()
                row[t] ^= 1<<h
                keep = ((1<<28)-1)^sum(1<<v for v in S)
                assert len(S)<=3 and t not in S and h not in S and not reach(row,t,keep)>>h&1
                cuts.append((t,h,S))
            n,fail = check(adj)
            if fail is None:
                deg = [(m.bit_count(),sum(q>>v&1 for q in adj)) for v,m in enumerate(adj)]
                assert n==3683 and all(min(d)>=4 and d!=(4,4) for d in deg)
                assert {(t,h) for t,h,S in cuts}=={(t,h) for t,h in edges if deg[t][0]>4 and deg[h][1]>4}
                print("CANDIDATE lex E bits",bits,"switch",a,b,"masks",adj,
                      "heavy cuts",cuts,"connectivity passes",n,"degree histogram",Counter(deg),flush=True)
                return "candidate",pos,ce
            X,S,Y = fail
            crossing = {p for alts in slots for t,h,p in alts if X>>t&1 and Y>>h&1}
            assert 0 not in crossing and not crossing&model
            add(list(crossing))
            ce += 1
            if monotonic()-start>243: return "unknown",pos,ce
            res = solve(32000)
        return ("excluded" if res is False else "unknown"),pos,ce
    finally:
        f.delete()

# Only groups left unresolved in the preceding unrestricted-sign run.
prior = {(-1,-1),(0,11),(0,13),(1,12),(4,10),(4,13),(5,7),(5,12),
         (5,13),(6,7),(6,8),(6,12),(2,4),(4,5),(5,6),(7,9),(11,12),(12,13)}
groups = [(0,5)]+[g for g in combinations(range(14),2) if g not in prior and g!=(0,5)]
assert len(groups)==74
start = monotonic()
status = {}
prefix = Counter()
for g in groups:
    result,p,ce = layer(*g)
    status[g] = result
    if result=="excluded": prefix[p]+=1
    if len(status)<=4 or len(status)%8==0 or result=="candidate":
        print("group",len(status),g,result,p,ce,"cumulative",dict(Counter(status.values())),
              "seconds",round(monotonic()-start,1),flush=True)
    if result=="candidate" or monotonic()-start>240: break
excluded = {g for g,r in status.items() if r=="excluded"}
print("new exclusions",sorted(excluded))
print("still unresolved",sorted(set(groups)-excluded))
print("UNSAT prefix lengths",sorted(prefix.items()))
mix = Counter()
for u,w in excluded|prior:
    for a,b in ([(a,b) for a in out[u] for b in out[w]] if u>=0 else [(None,None)]):
        h = 26
        if a is not None:
            h += int(a[0] in R and b[1] in C)+int(b[0] in R and a[1] in C)-int(a in priority)-int(b in priority)
        mix[h]+=1
print("cumulative excluded switch choices, all signs, by heavy count",sorted(mix.items()))
```
