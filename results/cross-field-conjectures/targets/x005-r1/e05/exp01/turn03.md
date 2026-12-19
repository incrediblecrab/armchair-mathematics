```python
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import combinations
from struct import Struct
from hashlib import sha256
from ctypes import CDLL
import random, shutil, tempfile, time
import pysolvers
from pysat.solvers import Solver

# Do not assume one runner inherited another runner's working directory.
cwd = Path.cwd()
old = cwd / "k4-profile-audit-hcq24wiv" / "keys.bin"
print("Previous key file visible:", old.is_file(), flush=True)
lib = CDLL(pysolvers.__file__)
print("Native synthesis interfaces:", {
    s: hasattr(lib, s) for s in ("lglinit", "lgladd", "lglsat", "lglderef",
                                 "lglrelease", "ccadical_init", "ipasir_init")
}, "compiler:", shutil.which("c++"), flush=True)
out = Path(tempfile.mkdtemp(prefix="k4-standalone-", dir=cwd))
K = Struct("<8B8H")
END = 32767

def words(a=()):
    if len(a) == 8:
        yield a
    else:
        for i in range(min(4, 2 + max(a, default=-1))):
            if a.count(i) < 2:
                yield from words(a+(i,))

@lru_cache(None)
def bits(p):
    return tuple(i for i in range(16) if p & (1 << i))

@lru_cache(None)
def lattice(gens):
    a = frozenset(gens)
    while True:
        b = a | {x&y for x,y in combinations(a,2)} | {x|y for x,y in combinations(a,2)}
        if a == b:
            return tuple(sorted(a))
        a = b

@lru_cache(None)
def domains(c):
    p,ds = 0,[1]
    for i in c:
        p |= 1 << i
        ds.append(sum(1 << x for x in range(16) if x & ~p == 0))
    return ds

@lru_cache(None)
def pull(w,b,d):
    return sum(1 << h for h in bits(d) if w >> (h|b) & 1)

def enumerate_keys(c):
    d = domains(c)
    def back(i,t):
        if i < 0:
            yield K.pack(*c,*t)
            return
        # Independently generate each gap directly from the first colored
        # exits, not recursively by restricting an already closed lattice.
        gen = tuple(sorted({e & d[i+1] for e in (*t,END)}))
        after = lattice(gen)
        for e in sorted({pull(w,1 << c[i],d[i]) for w in after}):
            yield from back(i-1,(e,)+t)
    yield from back(7,())

t0 = time.monotonic()
keys = b"".join(k for c in words() for k in enumerate_keys(c))
digest = sha256(keys).hexdigest()
(out/"keys.bin").write_bytes(keys)
print("Independent keys:", len(keys)//24, digest, "in", round(time.monotonic()-t0,2),
      "seconds", flush=True)
assert digest == "a8eae1dbf52eabc856bce3be1771edd3b163874b3809e51140b33a1934ad2308"

def make(raw):
    a = K.unpack(raw)
    c,t = a[:8],a[8:]
    d = domains(c)
    suff = [0]*9
    for g in reversed(range(8)):
        suff[g] = suff[g+1] | 1 << c[g]
    L = [sum(1<<x for x in range(16) if x|s == 15) for s in suff]
    nodes = []
    for g in range(9):
        for p in lattice(tuple(sorted({x & d[g] for x in (*t[g:],END)}))):
            nodes.append((g,g,0,p,d[g],p))
        if g < 8:
            b = 1<<c[g]
            def image(p):
                return sum(1<<x for x in {h|b for h in bits(p)})
            nodes.append((g,g+1,b,t[g],image(d[g]),image(t[g])))
    can = [L[g]&w for _,g,_,_,_,w in nodes]
    edges = [[] for _ in nodes]
    for v,(_,g,_,_,D,w) in enumerate(nodes):
        for z,(j,k,b,e,_,_) in enumerate(nodes):
            if j < g:
                continue
            e0 = e&D
            if (w&~e0) and (e0&~w):
                continue
            for x in bits(can[v]&e0):
                h = x|b
                assert h != 15
                if L[k] >> h & 1:
                    edges[v].append((x,z,h))
    return c,t,nodes,can,edges,L

def synthesize(model,mode):
    c,t,nodes,can,edges,L = model
    start = next((v for v,(j,k,_,_,_,w) in enumerate(nodes) if j==k==0 and w&1),None)
    if start is None:
        return [(15,15)]*len(nodes),0
    ordinary = mode == "ordinary"
    R = [[sum(1<<y for y in range(16) if not h&~y) for h in range(16)] for _ in L]
    if mode == "dom":
        for g in reversed(range(9)):
            for h in range(16):
                p = 0
                for y in range(16):
                    if h==15 and y!=15 or (L[g]>>h&1) and not (L[g]>>y&1):
                        continue
                    if all(not (t[j]>>y&1) or
                           (t[j]>>h&1 and R[j+1][h|(1<<c[j])]>>(y|(1<<c[j]))&1)
                           for j in range(g,8)):
                        p |= 1<<y
                R[g][h] = p
    from itertools import count
    ids = count(1)
    f = [[next(ids),next(ids)] for _ in c] if ordinary else []
    slots = [[{x:next(ids) for x in bits(p)} for q in range(2 if ordinary else 1)] for p in can]
    clauses = [[slots[start][0][0]]]
    for sl in slots:
        for a in sl:
            for z in combinations(a.values(),2 if ordinary else 3):
                clauses.append([-v for v in z])
    for v,es in enumerate(edges):
        for x,z,h in es:
            if z == v:  # Same type can take identity update; replay still includes it.
                continue
            j,k,b,*_ = nodes[z]
            ys = bits(can[z] & R[k][h])
            for q,row in enumerate(slots[v]):
                n = -row[x]
                if ordinary and b:
                    for m in (0,1):
                        clauses.append([n, f[j][q] if m==0 else -f[j][q]] +
                                       [slots[z][m][y] for y in ys])
                else:
                    clauses.append([n]+[slots[z][q][y] for y in ys])
    with Solver(name="g4", bootstrap_with=clauses) as S:
        if not S.solve():
            return None
        on = set(S.get_model())
    reps = []
    for sl in slots:
        if ordinary:
            reps.append(tuple(next((x for x,v in row.items() if v in on),15) for row in sl))
        else:
            xs = [x for x,v in sl[0].items() if v in on]
            reps.append(tuple((xs+[15,15])[:2]))
    flags = sum(1<<(2*j+q) for j in range(len(f)) for q in range(2) if f[j][q] in on)
    # Materialize fixed bit updates. Replay below will not consult domination.
    table = {}
    for v,es in enumerate(edges):
        for x,z,h in es:
            j,k,b,*_ = nodes[z]
            for q,y in enumerate(reps[v]):
                if x != y:
                    continue
                if ordinary:
                    m = flags>>(2*j+q)&1 if b else q
                else:
                    m = next(i for i,a in enumerate(reps[z]) if a!=15 and R[k][h]>>a&1)
                table[v,q,z] = m
    return reps,table

def replay(model,controller):
    c,t,nodes,can,edges,L = model
    reps,updates = controller
    start = next((v for v,(j,k,_,_,_,w) in enumerate(nodes) if j==k==0 and w&1),None)
    if start is None:
        return 0,0,0
    seen = {(start,0,0)}
    todo = list(seen)
    transitions = same = 0
    while todo:
        v,q,h = todo.pop()
        x = reps[v][q]
        _,g,_,_,D,w = nodes[v]
        assert x!=15 and w>>x&1 and L[g]>>h&1
        for z,(j,k,b,e,_,_) in enumerate(nodes):
            if j < g or not (e>>x&1):
                continue
            e0 = e&D
            if w&~e0 and e0&~w:
                continue
            a = h|b
            transitions += 1
            same += g==j==k
            assert a!=15, (v,q,h,x,z)
            if L[k]>>a&1:
                key = (v,q,z)
                assert key in updates, ("live actual, retired virtual",key,h,x)
                dest = z,updates[key],a
                if dest not in seen:
                    seen.add(dest)
                    todo.append(dest)
    return len(seen),transitions,same

indices = sorted(random.Random(41026).sample(range(len(keys)//24),240))
counts, totals, timing = Counter(), Counter(), Counter()
failure = None
for i in indices:
    ts = time.monotonic()
    model = make(keys[24*i:24*i+24])
    timing["construct"] += time.monotonic()-ts
    for mode in ("ordinary","edges","dom"):
        ts = time.monotonic()
        result = synthesize(model,mode)
        timing[mode] += time.monotonic()-ts
        if result is not None:
            ts = time.monotonic()
            try:
                visits,trans,same = replay(model,result)
            except (AssertionError,TypeError) as err:
                failure = i,model[:2],mode,repr(err)
                break
            timing["replay"] += time.monotonic()-ts
            counts[mode] += 1
            totals.update(triples=visits,transitions=trans,same_gap=same)
            break
    else:
        failure = i,model[:2],"no sufficient controller"
    if failure:
        break
print("Sample certificate classes:",dict(counts),"replay:",dict(totals))
print("Stage seconds:",{k:round(v,3) for k,v in timing.items()},"first discrepancy:",failure)
print("This run's key stream:",out/"keys.bin")
```
