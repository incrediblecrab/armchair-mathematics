```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Optimize the fixed tier using a different encoding: enumerate actual cuts,
# without introducing unknown shores or assuming a heavy-arc forest.
start = monotonic()
V = tuple(range(15))
L,R,T = V[:6],V[6:12],V[12:]
a,b,z = T
A = (1<<15)-1
private = [{3,4},{2,4,5},{0,3},{2},{1,5},{0,1,4}]
F,O = [],[]
for u in V:
    for v in V:
        if u==v or (u in L and v in R) or (u in R and v in L):
            continue
        if u in L and v in L:
            if v in private[u]: F.append((u,v))
        elif u in R and v in R:
            if u-6 in private[v-6]: F.append((u,v))
        elif not ((u==b and v in (1,4,5)) or (v==a and u in (7,10,11))):
            O.append((u,v))
edges = O+F
idx = {e:i for i,e in enumerate(edges)}
of = (1<<len(O))-1

def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v

def unions(which):
    m = [sum(1<<j for j,e in enumerate(edges) if e[which]==i) for i in V]
    u = [0]*(A+1)
    for x in range(1,A+1):
        t = x & -x
        u[x] = u[x^t] | m[t.bit_length()-1]
    return u

row,col = unions(0),unions(1)
buckets = {e:set() for e in F}
zero = set()
partitions = 0
for i,j in combinations(V,2):
    rest = A ^ (1<<i) ^ (1<<j)
    x = (rest-1)&rest
    while x:
        cross = row[x]&col[rest^x]
        fixed = cross & ~of
        if fixed==0:
            zero.add(cross)
        elif fixed&(fixed-1)==0:
            buckets[edges[fixed.bit_length()-1]].add(cross&of)
        x = (x-1)&rest
        partitions += 1
assert partitions==105*(2**13-2)
def minimal(xs,impossible=()):
    out = []
    for x in sorted(xs,key=lambda y:(y.bit_count(),y)):
        if not any((c&x)==c for c in impossible) and not any((c&x)==c for c in out):
            out.append(x)
    return out

cuts = minimal(zero)
assert cuts and 0 not in cuts
buckets = {e:minimal(ss,cuts) for e,ss in buckets.items()}
print("ordered partitions",partitions,"distinct optional-only cuts",len(zero),
      "inclusion-minimal",len(cuts),"surviving fixed-arc witness masks",
      sum(map(len,buckets.values())),flush=True)

pool = IDPool(start_from=len(O)+1)
new = pool.id
cnf = []
def cardio(ls,k,lower=False,guard=()):
    if lower and k<=0 or not lower and k>=len(ls): return
    if lower and k>len(ls) or not lower and k<0:
        cnf.append(list(guard)); return
    enc = (CardEnc.atleast if lower else CardEnc.atmost)(ls,k,vpool=pool)
    cnf.extend(list(guard)+c for c in enc.clauses)

# Strong connectivity follows exactly from the positive cut clauses.
# To avoid (3,3), select a direction with degree >=4 at each vertex.
for i in V:
    h = new()
    for side,guard in ((0,[-h]),(1,[h])):
        ls = [j+1 for j,e in enumerate(O) if e[side]==i]
        cardio(ls,4-sum(e[side]==i for e in F),True,guard)
opts = {e:[] for e in O}
for cut in cuts:
    js = list(bits(cut))
    ls = [j+1 for j in js]
    cnf.append(ls)
    w = new()
    if len(ls)<=6:
        cnf.extend([-w,-p,-q] for p,q in combinations(ls,2))
    else:
        cardio(ls,1,False,[-w])
    for j in js: opts[O[j]].append(w)
noarc = {}
bad = {}
for e in edges:
    d = bad[e] = new()
    if e in opts:
        f = idx[e]+1
        cnf.extend([[-d,f],[-f,d]+opts[e]])
    elif 0 in buckets[e]:
        cnf.append([-d])
    else:
        ws = []
        for mask in buckets[e]:
            if mask not in noarc:
                noarc[mask] = w = new()
                cnf.extend([-w,-(j+1)] for j in bits(mask))
            ws.append(noarc[mask])
        cnf.append([d]+ws)

def g(i):
    return i+6 if i<6 else i-6 if i<12 else {a:b,b:a,z:z}[i]
def mirror(e):
    return g(e[1]),g(e[0])
assert set(map(mirror,F))==set(F) and set(map(mirror,O))==set(O)
parts = {name:[e for e in edges if e[0] in bag or e[1] in bag]
         for name,bag in (("left",L),("right",R))}
parts["total"] = edges
rhs = {}
top = pool.top
for name,es in parts.items():
    with ITotalizer(lits=[bad[e] for e in es],ubound=len(es),top_id=top) as c:
        top = c.top_id
        rhs[name] = list(c.rhs)
        cnf.extend(c.cnf.clauses)
sym = top+1
for e in O:
    p,q = idx[e]+1,idx[mirror(e)]+1
    if p<q: cnf.extend([[-sym,-p,q],[-sym,p,-q]])

ds = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
def reach(rows,m,u):
    seen = todo = 1<<u
    while todo:
        t = todo & -todo
        todo ^= t
        d = rows[t.bit_length()-1]&m&~seen
        todo |= d
        seen |= d
    return seen

def audit(rows):
    rev = [sum(1<<i for i in V if rows[i]>>j&1) for j in V]
    assert all(max(x.bit_count(),y.bit_count())>=4 for x,y in zip(rows,rev))
    for s in ds:
        m = A^s
        u = next(bits(m))
        assert reach(rows,m,u)==reach(rev,m,u)==m
    disp = set()
    for u in V:
        for v in bits(rows[u]):
            rows[u] ^= 1<<v
            if all(reach(rows,A^s,u)>>v&1 for s in ds if not s&((1<<u)|(1<<v))):
                disp.add((u,v))
            rows[u] ^= 1<<v
    return {name:len(disp.intersection(es)) for name,es in parts.items()},disp

def solve(s,ass,t):
    tm = Timer(max(.05,t),s.interrupt); tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

bestrows = [28696,28724,28681,28676,12322,8211,14592,27648,12928,12608,10432,25728,1802,16900,97]
best,disp = audit(bestrows)
best_total = best["total"]
lo = {"left":0,"total":0}
hi = {"left":best["left"],"total":best_total}
proved = {}
def test(s,name,d,secs,mirror_only=False):
    global bestrows, best_total
    ass = [-rhs[name][d]] + ([sym] if mirror_only else [])
    ok = solve(s,ass,secs)
    if ok is True:
        pos = set(x for x in s.get_model() if x>0)
        chosen = F + [e for j,e in enumerate(O) if j+1 in pos]
        rows = [sum(1<<v for u,v in chosen if u==i) for i in V]
        stats,missed = audit(rows)
        assert stats[name]<=d
        hi["left"] = min(hi["left"],stats["left"],stats["right"])
        hi["total"] = min(hi["total"],stats["total"])
        if stats["total"]<best_total:
            best_total = stats["total"]
            bestrows = rows
            print("attainer 121/121; arcs",len(chosen),"misses",stats,"masks",rows,
                  "dispensable",sorted(missed),flush=True)
    elif ok is False and not mirror_only:
        lo[name] = max(lo[name],d+1)
        if name=="left": lo["total"] = max(lo["total"],2*lo["left"])
        proved[name] = max(proved.get(name,-1),d)
    print("test",name,d,"mirror-only",mirror_only,"SAT?",ok,"bounds",lo,hi,
          "elapsed",round(monotonic()-start,1),flush=True)
    return ok

with Solver(name="g4",bootstrap_with=cnf) as s:
    for name in ("left","total"):
        unknown = set()
        if name=="total" and lo[name]<hi[name]:
            test(s,name,(lo[name]+hi[name]-1)//2,9,True)
        while lo[name]<hi[name] and monotonic()-start<(105 if name=="left" else 190):
            choices = [d for d in range(lo[name],hi[name]) if d not in unknown]
            if not choices: break
            d = min(choices,key=lambda j:abs(j-(hi[name]+lo[name]-1)/2))
            if test(s,name,d,18 if name=="left" else 27) is None: unknown.add(d)
print("fixed-tier final intervals",lo,hi,flush=True)

# Check the most informative lower bound again with unit propagation.
if "total" in proved and proved["total"]+1>2*(proved.get("left",-1)+1):
    tag = "total"
elif "left" in proved:
    tag = "left"
else:
    tag = None
if tag:
    d = proved[tag]
    formula = cnf+[[-rhs[tag][d]]]
    with Solver(name="g4",bootstrap_with=formula,with_proof=True) as s:
        ok = solve(s,[],min(35,237-(monotonic()-start)))
        proof = s.get_proof() if ok is False else None
    if proof is not None:
        digest = sha256()
        steps = 0
        with Solver(name="m22",bootstrap_with=formula) as p:
            empty = False
            for line in proof:
                if line.startswith("d "): continue
                c = list(map(int,line.split()))
                assert c.pop()==0
                assert not p.propagate(assumptions=[-l for l in c])[0]
                p.add_clause(c)
                digest.update((" ".join(map(str,c+[0]))+"\n").encode())
                steps += 1
                if not c: empty = True; break
            if not empty:
                assert not p.propagate()[0]
                digest.update(b"0\n"); steps += 1
        print("checked fixed",tag,"minimum >=",d+1,"RUP additions",steps,
              "SHA256",digest.hexdigest(),flush=True)
    else:
        print("proof rerun status",ok,flush=True)
```
