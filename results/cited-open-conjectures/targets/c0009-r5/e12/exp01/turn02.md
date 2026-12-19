```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose3, Minisat22

# Independently check the unrestricted-S result using only clauses from
# actual sorted subsets: no ranks, pair assumptions, or learned pair cores.
start = monotonic()
V = range(28)
edges = list(combinations(V, 2))
blocks = [range(7), range(16, 21), range(21, 28)]
fixed = {e for block in blocks for e in combinations(block, 2)}
owner = {v: block for block in blocks for v in block}
ID = [[0]*28 for _ in V]
for i, (u,v) in enumerate(edges, 1):
    if (u,v) not in fixed:
        ID[u][v] = ID[v][u] = i

def zig(z):
    return tuple(z[i//2] if i % 2 == 0 else z[-1-i//2] for i in range(len(z)))

paths, cycles = {}, {}
def path_clause(p):
    z = tuple(sorted(p))
    assert len(set(z)) == len(z) == 9 and p in (zig(z), zig(z[::-1]))
    return tuple(sorted(t for u,v in zip(p,p[1:]) if (t := ID[u][v])))

for i,j,k,l in combinations(V,4):
    ids = (ID[i][j], ID[j][k], ID[k][l], ID[i][l])
    if all(ids):
        cycles[tuple(sorted(-t for t in ids))] = (i,j,k,l)

# Seed with complete nine-vertex paths whose last edges are fixed red.
for k in (2,3,4):
    for sub in combinations(V,k+1):
        for p in (zig(sub), zig(sub[::-1])):
            u,v = p[-2:]
            ins = [w for w in owner.get(v, ()) if min(u,v) < w < max(u,v)]
            if len(ins) < 8-k:
                continue
            ins = ins[:8-k]
            while ins:
                p += (ins.pop(0 if p[-2] < p[-1] else -1),)
            paths[path_clause(p)] = p

def limited(s, seconds, assumptions=()):
    timer = Timer(max(0.01, seconds), s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        return s.solve_limited(assumptions=list(assumptions), expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def certify(blue):
    print("blue larger neighbors:", [[v for v in V if u<v and ID[u][v] in blue]
                                     for u in V], flush=True)
    f = r = c = n9 = n4 = 0
    for z in combinations(V,9):
        n9 += 1
        for direction,p in enumerate((zig(z), zig(z[::-1]))):
            if all(ID[u][v] not in blue for u,v in zip(p,p[1:])):
                if direction: r += 1
                else: f += 1
    for i,j,k,l in combinations(V,4):
        n4 += 1
        c += all(t in blue for t in (ID[i][j],ID[j][k],ID[k][l],ID[i][l]))
    print("subsets and (F,R,C):", n9,n4,(f,r,c), flush=True)
    assert (n9,n4,f,r,c) == (6906900,20475,0,0,0)

base = list(cycles) + list(paths)
print("initial primitive cycle and path clauses:", len(cycles),len(paths), flush=True)
models = 0
with Minisat22(bootstrap_with=base) as s:
    while monotonic()-start < 160:
        res = limited(s, 162-(monotonic()-start))
        if res is not True:
            break
        models += 1
        blue = {t for t in s.get_model() if t>0 and t <= len(edges)
                and edges[t-1] not in fixed}
        # Extract literal path witnesses from this rejected model.
        best, new = {}, {}
        for span in range(1,28):
            for a in range(28-span):
                b = a+span
                for u,v in ((a,b),(b,a)):
                    if ID[u][v] in blue:
                        best[u,v] = (u,)
                        continue
                    tail = max((best[v,w] for w in range(a+1,b)),
                               key=len, default=(v,))
                    q = best[u,v] = (u,) + tail
                    for i in range(len(q)-8):
                        p = q[i:i+9]
                        cl = path_clause(p)
                        assert cl not in paths and not any(t in blue for t in cl)
                        new[cl] = p
        if not new:
            certify(blue)
            break
        for cl in new:
            s.add_clause(cl)
        paths.update(new)
    else:
        res = None
print("unrestricted direct-clause check:", res, "intermediate models:", models,
      "path clauses:", len(paths), "elapsed:", round(monotonic()-start,2), flush=True)

if res is False:
    base = sorted(set(cycles) | set(paths))
    # Extract a smaller set of primitive witnesses; proof checking does not
    # depend on whether this optional trimming succeeds.
    first = len(edges)+1
    with Minisat22(bootstrap_with=[[-(first+i), *cl] for i,cl in enumerate(base)]) as s:
        active = list(range(first,first+len(base)))
        for _ in range(3):
            if limited(s, 12, active) is not False:
                break
            core = sorted(s.get_core())
            assert set(core) <= set(active)
            if core == active:
                break
            active = core
        base = [base[t-first] for t in active]

    for cl in base:
        if cl in paths:
            assert path_clause(paths[cl]) == cl
        else:
            i,j,k,l = cycles[cl]
            assert i<j<k<l and cl == tuple(sorted(
                (-ID[i][j],-ID[j][k],-ID[k][l],-ID[i][l]))) and max(cl)<0
    print("witness clauses: cycles, paths, maximum nonfixed edges of a path:",
          sum(cl in cycles for cl in base), sum(cl in paths for cl in base),
          max(len(cl) for cl in base if cl in paths), flush=True)

    with Glucose3(bootstrap_with=base, with_proof=True) as prover:
        result = limited(prover, min(55, 250-(monotonic()-start)))
        proof = prover.get_proof() if result is False else None
    if proof is not None:
        checked = 0
        with Minisat22(bootstrap_with=base) as checker:
            for line in [*proof, "0"]:
                if line.startswith("d"):
                    continue
                row = list(map(int,line.split()))
                assert row[-1] == 0
                cl = row[:-1]
                ok,_ = checker.propagate(assumptions=[-t for t in cl])
                assert not ok, ("non-RUP clause", checked, cl)
                checked += 1
                if not cl:
                    break
                checker.add_clause(cl)
        digest = sha256("".join(" ".join(map(str,cl))+" 0\n"
                                for cl in base).encode()).hexdigest()
        print("RUP additions checked through empty clause:", checked,
              "primitive CNF clause-stream SHA256:", digest, flush=True)
    else:
        print("fresh proof-generation solve:", result, flush=True)
```
