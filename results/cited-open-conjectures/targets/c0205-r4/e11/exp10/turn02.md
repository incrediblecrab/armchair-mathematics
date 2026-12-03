```python
from itertools import combinations, product
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m>>v&1]
R = {u for u,m in enumerate(base) if m.bit_count()>4}
C = {v for v in range(14) if sum(m>>v&1 for m in base)>4}
H = [e for e in E if e[0] in R and e[1] in C]
V = H+[(2,1),(7,9),(7,12),(6,1),(7,13),(5,3),(3,1)]
bit = {e:i+1 for i,e in enumerate(V)}
assert len(bit)==20
out = [[e for e in E if e[0]==u] for u in range(14)]
FULL = (1<<28)-1

def realize(bits, a, b):
    adj = [0]*28
    slots = []
    for e in E:
        u,v = e
        j = bit.get(e,0)
        z = (bits>>(j-1))&1 if j else 0
        for s in (0,1):
            t = (b[0] if e==a else a[0] if e==b else u) if not s else u+14
            h = v+14*(s^z)
            assert t!=h and not adj[t]>>h&1
            adj[t] |= 1<<h
            slots.append((t,h))
    return adj,slots

def reach(adj,root,keep):
    got = todo = 1<<root
    while todo:
        b = todo & -todo
        new = adj[b.bit_length()-1] & keep & ~got
        todo = (todo^b)|new
        got |= new
    return got

def check(adj):
    rev = [sum((m>>v&1)<<u for u,m in enumerate(adj)) for v in range(28)]
    count = 0
    for d in range(4):
        for S in combinations(range(28),d):
            keep = FULL ^ sum(1<<v for v in S)
            root = (keep&-keep).bit_length()-1
            count += 1
            x = reach(adj,root,keep)
            if x!=keep: return count,(x,S,keep^x)
            y = reach(rev,root,keep)
            if y!=keep: return count,(keep^y,S,y)
    assert count==3683
    return count,None

# Count simple parameter settings independently of SAT. Only the two
# incoming heads at the switched tails can introduce a loop or duplicate.
def simple_count(a,b):
    if a is None: return 1<<20
    u,v = a
    w,z = b
    relevant = {e for e in (a,b,(u,z),(w,v)) if e in bit}
    result = 0
    for vals in product((0,1),repeat=len(relevant)):
        g = dict(zip(sorted(relevant),vals))
        def head(e): return e[1]+14*g.get(e,0)
        if head(b)==u or head(a)==w: continue
        if (u,z)!=a and (u,z) in out[u] and head((u,z))==head(b): continue
        if (w,v)!=b and (w,v) in out[w] and head((w,v))==head(a): continue
        result += 1
    return result << (20-len(relevant))

def layer(u,w):
    pool = IDPool(start_from=21)
    f = Solver(name="cadical195")
    select = {}
    if u>=0:
        for t in (u,w):
            opts = [pool.id() for _ in out[t]]
            select.update(zip(out[t],opts))
            f.add_clause(opts)
            for x,y in combinations(opts,2): f.add_clause([-x,-y])

    # A slot alternative is (actual tail, actual head, activation literal);
    # 0 denotes unconditionally active. Vertex labels are u+14*sheet.
    conj = {}
    def both(x,y):
        if not x or not y: return x or y
        key = tuple(sorted((x,y)))
        if key not in conj:
            p = conj[key] = pool.id()
            f.append_formula([[-p,x],[-p,y],[p,-x,-y]])
        return conj[key]
    slots, tags = [],[]
    occupy = defaultdict(list)
    for e in E:
        t,h = e
        j = bit.get(e,0)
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
                    if T==A: f.add_clause([-p] if p else [])
                    for q,idx in occupy[T,A]:
                        if idx!=len(slots):
                            f.add_clause([-z for z in (p,q) if z])
                    occupy[T,A].append((p,len(slots)))
            slots.append(alts)
            tags.append((e,s))

    def heavy(t,h): return t%14 in R and h%14 in C
    tests = [i for i,alts in enumerate(slots) if any(heavy(t,h) for t,h,_ in alts)]
    priority = [(10,4),(7,0),(7,1),(8,0),(8,2),(9,1),(10,2),
                (12,4),(11,5),(13,5),(9,3),(11,3),(12,6)]
    assert set(priority)==set(H)
    tests.sort(key=lambda i:(priority.index(tags[i][0]) if tags[i][0] in H else 13,
                             tags[i][1],tags[i][0]))
    witness = {}
    def add(i):
        L = [pool.id() for _ in range(28)]
        S = [pool.id() for _ in range(28)]
        witness[i]=S
        f.append_formula(CardEnc.atmost(S,3,vpool=pool,encoding=EncType.seqcounter).clauses)
        f.append_formula([[-x,-z] for x,z in zip(L,S)])
        for k,alts in enumerate(slots):
            for t,h,p in alts:
                guard = [-p] if p else []
                if k!=i:
                    f.add_clause(guard+[-L[t],L[h],S[h]])
                elif heavy(t,h):
                    for lit in (L[t],-L[h],-S[h]): f.add_clause(guard+[lit])

    def solve(n):
        f.conf_budget(n)
        return f.solve_limited()
    try:
        for pos,i in enumerate(tests,1):
            add(i)
            if pos not in (2,6,12,18,24,len(tests)): continue
            res = solve(3500 if pos<len(tests) else 45000)
            if res is False: return "excluded",pos
        while res is True:
            model = set(f.get_model())
            bits = sum(1<<j for j in range(20) if j+1 in model)
            a,b = (next(e for e in out[t] if select[e] in model) for t in (u,w)) if u>=0 else (None,None)
            adj,edges = realize(bits,a,b)
            cuts = []
            for i,(t,h) in enumerate(edges):
                assert [(T,A) for T,A,p in slots[i] if not p or p in model]==[(t,h)]
                if not heavy(t,h): continue
                S = tuple(v for v,p in enumerate(witness[i]) if p in model)
                row = adj.copy()
                row[t] ^= 1<<h
                keep = FULL^sum(1<<v for v in S)
                assert len(S)<=3 and t not in S and h not in S and not reach(row,t,keep)>>h&1
                cuts.append((t,h,S))
            n,fail = check(adj)
            if fail is None:
                deg = [(m.bit_count(),sum(q>>v&1 for q in adj)) for v,m in enumerate(adj)]
                assert all(min(d)>=4 and d!=(4,4) for d in deg)
                assert {(t,h) for t,h,S in cuts}=={(t,h) for t,h in edges if deg[t][0]>4 and deg[h][1]>4}
                print("CANDIDATE bits",bits,"switch",a,b,"masks",adj,
                      "heavy cuts",cuts,"connectivity passes",n,"degree histogram",Counter(deg),flush=True)
                return "candidate",pos
            X,S,Y = fail
            crossing = {p for alts in slots for t,h,p in alts if X>>t&1 and Y>>h&1}
            assert 0 not in crossing and not crossing&model
            f.add_clause(list(crossing))
            res = solve(45000)
            if monotonic()-start>235 and res is not False: return "unknown",pos
        return ("excluded" if res is False else "unknown"),pos
    finally:
        f.delete()

start = monotonic()
groups = [(-1,-1)]+sorted(combinations(range(14),2),
    key=lambda g:(not ((g[0] in R)^(g[1] in R)),g))
unknown, excluded = [],[]
simple = Counter()
pairs = Counter()
prefix = Counter()
for u,w in groups:
    status,pos = layer(u,w)
    if status=="candidate": break
    if status=="excluded":
        excluded.append((u,w))
        prefix[pos]+=1
        for a,b in (product(out[u],out[w]) if u>=0 else [(None,None)]):
            h = 2*len(H)
            if a is not None:
                h += int(a[0] in R and b[1] in C)+int(b[0] in R and a[1] in C)-int(a in H)-int(b in H)
            pairs[h]+=1
            simple[h]+=simple_count(a,b)
    else:
        unknown.append((u,w))
    if (len(excluded)+len(unknown))%10==0:
        print("groups processed",len(excluded)+len(unknown),"excluded",len(excluded),
              "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235: break
done = set(excluded+unknown)
print("bounded signs; group (-1,-1) means no switch; others include EVERY choice of two arcs at those tails")
print("groups excluded",len(excluded),"unknown",unknown,"unprocessed",[g for g in groups if g not in done])
print("excluded switch choices by resulting heavy count",sorted(pairs.items()))
print("excluded SIMPLE parameter settings by resulting heavy count",sorted(simple.items()))
print("UNSAT prefix lengths across excluded groups",sorted(prefix.items()),"seconds",round(monotonic()-start,2))
```
