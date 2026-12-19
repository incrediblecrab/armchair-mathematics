```python
from time import monotonic
import tempfile

program = r'''
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

seeds = [
    "089 078 017 127 237 357 345 567",
    "089 078 017 127 237 347 457 567",
    "019 129 239 389 378 367 356 345",
]
outer = (4, 5, 9, 10, 14, 15)
def edges(t):
    return combinations(sorted(t), 2)

def options(i):
    seed = [tuple(map(int, s)) for s in seeds[i].split()]
    dual = [{j for j, u in enumerate(seed) if len(set(t) & set(u)) == 2} for t in seed]
    root = {j for j, t in enumerate(seed) if {3, 7} <= set(t)}
    assert len(root) == 2
    j = (i + 1) % 3
    labels = [0, *range(5*i+1, 5*i+6), *range(5*j+4, 5*j, -1), 16+i]
    variants = {}
    for mask in range(256):
        patch = {p for p in range(8) if mask >> p & 1}
        if patch:
            if not root <= patch:
                continue
            seen = set(root)
            while True:
                more = seen | (patch & set.union(*(dual[p] for p in seen)))
                if more == seen:
                    break
                seen = more
            if seen != patch:
                continue
        ec = Counter(e for p in patch for e in edges(seed[p]))
        rim = [e for e, n in ec.items() if n == 1]
        assert not patch or len(rim) == len(patch) + 2
        faces = [t for p, t in enumerate(seed) if p not in patch] + [(a,b,10) for a,b in rim]
        mapped = tuple(sorted(tuple(sorted(labels[v] for v in t)) for t in faces))
        assert mapped not in variants
        variants[mapped] = mask
    return [(mask, fs) for fs, mask in variants.items()]

opts = [options(i) for i in range(3)]
jobs = sorted((q for q in product(*opts) if any(m for m,f in q)),
              key=lambda q:(sum(m.bit_count() for m,f in q), tuple(m for m,f in q)))
print("sector options including unchanged:", [len(x) for x in opts], "ordered cores:", len(jobs), flush=True)

def test(q):
    masks = tuple(m for m, f in q)
    k = sum(bool(m) for m in masks)
    F = sorted(t for _, fs in q for t in fs)
    ec = Counter(e for t in F for e in edges(t))
    expected_outer = {tuple(sorted((outer[i-1], outer[i]))) for i in range(6)}
    assert set(e for e,n in ec.items() if n == 1) == expected_outer
    assert max(ec.values()) == 2 and len(F) == len(set(F)) == 24 + 2*k
    V = sorted({v for t in F for v in t})
    assert len(V) == 16+k and len(V)-len(ec)+len(F) == 1
    N = {v:set() for v in V}
    for a,b in ec:
        N[a].add(b)
        N[b].add(a)
    inc = {v:[i for i,t in enumerate(F) if v in t] for v in V}
    nf = len(F)
    X = lambda v,c: 1 + 4*v + c
    off = 4*(max(V)+1)+1
    R = [off+i for i in range(nf)]
    G = {v:off+nf+i for i,v in enumerate(V)}
    clauses = []
    for v in V:
        xs = [X(v,c) for c in range(4)]
        clauses.append(xs)
        clauses.extend([-a,-b] for a,b in combinations(xs,2))
        d = min(3,len(N[v]))
        for outside in combinations(range(4),5-d):
            clauses.append([-G[v]] + [X(u,c) for u in N[v] for c in outside])
    for i,t in enumerate(F):
        for a,b in edges(t):
            for c in range(4):
                clauses.append([-R[i],-X(a,c),-X(b,c)])
    flags = list(G.values()) + R
    def read(s):
        pos = set(s.get_model())
        col = {v:next(c for c in range(4) if X(v,c) in pos) for v in V}
        actual = {R[i] for i,t in enumerate(F) if len({col[v] for v in t}) == 3}
        actual.update(G[v] for v in V if len({col[u] for u in N[v]}) >= min(3,len(N[v])))
        return col, actual
    with Minisat22(bootstrap_with=clauses) as color:
        color.set_phases(flags)
        if color.solve(assumptions=flags):
            col,actual = read(color)
            assert actual == set(flags)
            return ["".join(str(col[v]) for v in V)]
        # Marking solver: U[v] iff no face incident to v is marked.
        U = {v:nf+1+i for i,v in enumerate(V)}
        with Minisat22() as marking:
            for v in V:
                ii = [1+i for i in inc[v]]
                marking.add_clause([U[v]]+ii)
                for f in ii:
                    marking.add_clause([-U[v],-f])
            M = set(range(nf))
            cert = []
            while True:
                touched = {v for i in M for v in F[i]}
                req = {R[i] for i in M} | {G[v] for v in V if v not in touched}
                preferred = req | set(G.values())
                if color.solve(assumptions=sorted(preferred)):
                    must = preferred
                elif color.solve(assumptions=sorted(req)):
                    must = req
                else:
                    tipped = [t for i,t in enumerate(F) if i not in M]
                    for j,i in enumerate(sorted(M),max(V)+1):
                        tipped.extend(tuple(sorted((a,b,j))) for a,b in edges(F[i]))
                    es = sorted({e for t in tipped for e in edges(t)})
                    print("CANDIDATE", masks, "core faces", F, "marked indices", sorted(M),
                          "outer", outer, "tipped faces", tipped, "tipped edges", es, flush=True)
                    return None
                col,actual = read(color)
                assert must <= actual
                # Preserve actual successes, then greedily enlarge this coverage class.
                must = set(actual)
                for f in flags:
                    if f not in must and color.solve(assumptions=sorted(must | {f})):
                        col,actual = read(color)
                        assert must | {f} <= actual
                        must = set(actual)
                bad = [v for v in V if G[v] not in actual]
                nonrainbow = [i for i in range(nf) if R[i] not in actual]
                assert not (set(nonrainbow) & M) and set(bad) <= touched
                cert.append("".join(str(col[v]) for v in V))
                # This clause is precisely the complement of the witness's class.
                marking.add_clause([i+1 for i in nonrainbow] + [U[v] for v in bad])
                if not marking.solve():
                    return cert
                model = set(marking.get_model())
                M = {i for i in range(nf) if i+1 in model}

def run(start=0, budget=235):
    begin = monotonic()
    hist = Counter()
    samples = {}
    i = start
    while i < len(jobs) and monotonic()-begin < budget:
        q = jobs[i]
        masks = tuple(m for m,f in q)
        cert = test(q)
        if cert is None:
            return -1
        k = sum(bool(m) for m in masks)
        hist[k,len(cert)] += 1
        kind = (k, len(cert)==1)
        if kind not in samples:
            samples[kind] = (masks, cert)
        i += 1
    print("range [start,stop):", start, i, "seconds", round(monotonic()-begin,2))
    print("histogram (modified sectors, number of witnesses):", sorted(hist.items()))
    print("certified labeled core-marking pairs:", sum(n*(1 << (24+2*k)) for (k,w),n in hist.items()))
    for kind,(masks,cert) in sorted(samples.items()):
        print("sample", kind, "patch masks", masks, "witness count", len(cert),
              "color words (ascending present vertex IDs)", cert if len(cert)<=16 else cert[:2])
    return i
'''
ns = {}
exec(program, ns)
stop = ns["run"]()
if stop != len(ns["jobs"]):
    with tempfile.NamedTemporaryFile(mode="w", prefix="decagon_patch_", suffix=".py", delete=False) as f:
        f.write(program)
    print("module for continuation:", f.name, "next index:", stop)
```
