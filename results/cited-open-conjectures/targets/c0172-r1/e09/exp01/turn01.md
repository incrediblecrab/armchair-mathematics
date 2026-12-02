```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="nt14_cluster_"))
module = work / "cluster.py"
module.write_text(r'''
from collections import Counter
from itertools import combinations
from random import Random
from pysat.solvers import Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def disk(seed):
    rng = Random(seed)
    sizes = (13 + seed % 4, 8 + (seed // 4) % 3, 5 + (seed // 12) % 2)
    rings, words, faces, n = [], [], [], 0
    for s in sizes:
        rings.append(tuple(range(n, n+s)))
        n += s
    for band, (A, B) in enumerate(zip(rings, rings[1:])):
        while True:
            w = list("O"*len(A) + "I"*len(B))
            rng.shuffle(w)
            w = "".join(w)
            runs = (w+w).split("I")
            if sum(w[i-1:i] != w[i] for i in range(1,len(w))) + (w[-1] != w[0]) < 6:
                continue
            if band == 0 and not 4 <= max(map(len, runs)) <= 6:
                continue
            break
        words.append(w)
        i = j = 0
        for step in w:
            a, b = A[i % len(A)], B[j % len(B)]
            if step == "O":
                i += 1
                faces.append((a, A[i % len(A)], b))
            else:
                j += 1
                faces.append((a, B[j % len(B)], b))
    C = rings[-1]
    faces.extend((C[i-1], C[i], n) for i in range(len(C)))
    return n+1, sizes[0], sorted(tuple(sorted(f)) for f in faces), (sizes, tuple(words))

def union_table(items):
    tables = []
    for i in range(0,len(items),8):
        t = [0]
        for x in items[i:i+8]:
            t += [v | x for v in t]
        tables.append(t)
    def union(mask):
        result = 0
        for t in tables:
            result |= t[mask & 255]
            mask >>= 8
        return result
    return union

def deficit(U, adj):
    slots = []
    for u in bits(U):
        a = adj[u]
        need = min(3,a.bit_count()) - (a & ~U).bit_count()
        if need > 0:
            slots.extend([a & U]*need)
    if len(slots) < 2:
        return 0
    owners = {}
    def augment(i, seen):
        for v in bits(slots[i]):
            if v not in seen:
                seen.add(v)
                if v not in owners or augment(owners[v], seen):
                    owners[v] = i
                    return True
        return False
    return sum(not augment(i,set()) for i in range(len(slots)))

def scan(n, rim, faces, limit, label):
    V = (1<<n)-1
    fm = [sum(1<<v for v in f) for f in faces]
    assert len(set(fm)) == len(faces) == 2*n-rim-2
    ec = Counter(e for f in faces for e in combinations(sorted(f),2))
    assert set(e for e,k in ec.items() if k == 1) == {
        tuple(sorted((i,(i+1)%rim))) for i in range(rim)}
    assert set(ec.values()) == {1,2}
    inc, adj = [0]*n, [0]*n
    for j,f in enumerate(faces):
        for v in f:
            inc[v] |= 1<<j
            adj[v] |= fm[j] ^ (1<<v)
    N = [tuple(bits(a)) for a in adj]
    cover = union_table(fm)
    ALL = (1<<len(faces))-1
    x = lambda v,c: 1 + 4*v+c
    q = [1+4*n+i for i in range(n)]
    p = [1+5*n+i for i in range(len(faces))]
    cnf = [[x(0,0)]]
    for v in range(n):
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(N[v]))
        if d >= 2:
            for forbidden in combinations(range(4),d-1):
                cnf.append([-q[v]] + [x(w,c) for w in N[v] for c in range(4)
                                       if c not in forbidden])
    for j,f in enumerate(faces):
        cnf.extend([-p[j],-x(a,c),-x(b,c)]
                   for a,b in combinations(f,2) for c in range(4))

    stat, hist, best = Counter(), Counter(), None
    good, impossible = [], []
    def colors(s):
        pos = set(s.get_model())
        return tuple(next(c for c in range(4) if x(v,c) in pos) for v in range(n))
    def check_full(c, marked):
        seen = [{c[w] for w in ns} for ns in N]
        degree = list(map(len,N))
        for j in bits(marked):
            f = faces[j]
            corner = {c[v] for v in f}
            assert len(corner) == 3
            missing = 6-sum(corner)
            for v in f:
                seen[v].add(missing)
                degree[v] += 1
        assert all(len(s) >= min(d,3) for s,d in zip(seen,degree))

    with Minisat22(bootstrap_with=cnf) as solver:
        layer = {1<<v:(adj[v],inc[v]) for v in range(rim)}
        for k in range(1,limit+1):
            nxt = {}
            stat[k,"connected"] = len(layer)
            for U,(around,hit) in layer.items():
                if k < limit:
                    for w in bits(around & ~U):
                        t = U | (1<<w)
                        if t not in nxt:
                            nxt[t] = around | adj[w], hit | inc[w]
                marked = ALL ^ hit
                if cover(marked) != V ^ U:
                    continue
                stat[k,"closed"] += 1
                h = deficit(U,adj)
                if not h:
                    continue
                hist[h] += 1
                stat[k,"deficient"] += 1
                us = tuple(bits(U))
                active = [q[v] for v in us]
                c = next((c for g,c in good if not (U & ~g)),None)
                if c is None and not any(U & t == t for t in impossible):
                    if solver.solve(assumptions=p+active):
                        c = colors(solver)
                        g = sum(1<<v for v in range(n)
                                if len({c[w] for w in N[v]}) >= min(3,len(N[v])))
                        good[:] = [(t,b) for t,b in good if t & ~g]
                        good.append((g,c))
                    else:
                        core = set(solver.get_core())
                        t = sum(1<<v for v in us if q[v] in core)
                        assert t
                        impossible.append(t)
                proper_impossible = c is None
                if proper_impossible:
                    stat[k,"requires_improper_base"] += 1
                    if not solver.solve(assumptions=active+[p[j] for j in bits(marked)]):
                        print("REDUCED_UNSAT", dict(label=label,n=n,rim=rim,faces=faces,
                              U=us,marked=[faces[j] for j in bits(marked)]),flush=True)
                        raise RuntimeError("Independently verify the printed candidate.")
                    c = colors(solver)
                check_full(c,marked)
                stat[k,"verified"] += 1
                score = (proper_impossible,h,len(us)-sum(v<rim for v in us))
                if best is None or score > best[0]:
                    best = score, label, us, "".join(map(str,c)), marked.bit_count()
            layer = nxt
    return stat,hist,best
''')
import sys, time
sys.path.insert(0,str(work))
from cluster import disk, scan, Counter

start = time.monotonic()
tot, hist, best, completed = Counter(), Counter(), None, 0
print("MODULE",module,flush=True)
for seed in range(32):
    n,r,F,description = disk(seed)
    s,h,b = scan(n,r,F,7,(seed,description))
    tot.update(s)
    hist.update(h)
    completed += 1
    if b is not None and (best is None or b[0] > best[0]):
        best = b
    print("DISK",seed,n,r,sum(h.values()),
          sum(s[k,"requires_improper_base"] for k in range(1,8)),flush=True)
    if time.monotonic()-start > 210:
        break
print("COMPLETE_DISKS",completed)
print("k connected closed Hall_deficient verified_full requires_improper_base")
for k in range(1,8):
    print(k,*(tot[k,col] for col in ("connected","closed","deficient","verified",
                                     "requires_improper_base")))
print("DEFICIENCY_HISTOGRAM",sorted(hist.items()))
print("EXAMPLE (score, disk, U, base coloring, number of centers)",best)
```
