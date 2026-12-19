```python
from itertools import combinations, product, islice
from functools import lru_cache
from time import monotonic
from math import comb
from pysat.solvers import Cadical195
import numpy as np

def ranks(a):
    return tuple(i // 2 if i % 2 == 0 else a - 1 - i // 2 for i in range(a))

@lru_cache(None)
def pair_cuts(a, s, t):
    # All inclusion-minimal path clauses supported on just these two blocks.
    raw = set()
    p = ranks(a)
    for sub in combinations(range(s + t), a):
        for order in (p, tuple(a - 1 - i for i in p)):
            mask = 0
            path = [sub[i] for i in order]
            for u, v in zip(path, path[1:]):
                lo, hi = sorted((u, v))
                if lo < s <= hi:
                    mask |= 1 << (lo * t + hi - s)
            raw.add(mask)
    minimal = set()
    for mask in sorted(raw, key=lambda x: (x.bit_count(), x)):
        sub = (mask - 1) & mask
        while sub and sub not in minimal:
            sub = (sub - 1) & mask
        if not sub:
            assert mask
            minimal.add(mask)
    return [tuple(i for i in range(s*t) if m >> i & 1) for m in sorted(minimal)]

def certify(blue, a):
    n = len(blue)
    rows = [[j for j in range(i+1, n) if blue[i,j]] for i in range(n)]
    print("BLUE ROWS", list(enumerate(rows)), flush=True)
    # Independent exhaustive enumeration directly in increasing rank order.
    p = ranks(a)
    total = 0
    red = [0, 0]
    it = combinations(range(n), a)
    while batch := list(islice(it, 32768)):
        s = np.array(batch, dtype=np.int16)
        total += len(s)
        for k, order in enumerate((p, tuple(a-1-i for i in p))):
            good = np.ones(len(s), dtype=bool)
            for u, v in zip(order, order[1:]):
                good &= ~blue[s[:,u], s[:,v]]
            red[k] += int(good.sum())
    assert total == comb(n, a)
    cyc = sum(1 for i,j,k,l in combinations(range(n),4)
              if blue[i,j] and blue[j,k] and blue[k,l] and blue[i,l])
    print("CERTIFICATE", a, n, total, comb(n,4), (*red,cyc), flush=True)
    assert (*red,cyc) == (0,0,0)

def search(a, d):
    sizes = [a-1-v for v in d]
    n = sum(sizes)
    assert n == (a-1)*7//2
    blocks, idx = [], 0
    for s in sizes:
        blocks.append(range(idx, idx+s))
        idx += s
    A,B,C,D = blocks
    # E=0 is fixed red, E=-1 fixed blue, positive E is a blue literal.
    E = [[0]*n for _ in range(n)]
    nv = 0
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    with Cadical195() as sat:
        add = sat.add_clause
        pairs = ((0,1),(1,2),(2,3),(0,3))
        for i,j in combinations(range(4),2):
            for u,v in product(blocks[i],blocks[j]):
                E[u][v] = E[v][u] = fresh() if (i,j) in pairs else -1
        for i,j in pairs:
            s,t = sizes[i],sizes[j]
            es = [E[u][v] for u,v in product(blocks[i],blocks[j])]
            for cl in pair_cuts(a,s,t):
                add([es[k] for k in cl])

        def conj(u,v):
            w = fresh()
            add([-w,u]); add([-w,v]); add([w,-u,-v])
            return w
        def equiv_or(lit, terms):
            add([-lit]+terms)
            for w in terms:
                add([lit,-w])
        for x in A:
            reach = {}
            for z in C:
                reach[z] = fresh()
                equiv_or(reach[z], [conj(E[x][y],E[y][z]) for y in B])
            for w in D:
                equiv_or(-E[x][w], [conj(reach[z],E[z][w]) for z in C])
                for y,z in product(B,C):
                    add([-E[x][w],-E[x][y],-E[y][z],-E[z][w]])

        models = cuts = 0
        while True:
            sat.conf_budget(600)
            ok = sat.solve_limited()
            if ok is None:
                yield models,cuts,sat.accum_stats()["conflicts"]
                continue
            if not ok:
                return "UNSAT",models,cuts,sat.accum_stats()["conflicts"]
            pos = {k for k in sat.get_model() if k>0}
            blue = [[e == -1 or e in pos for e in row] for row in E]
            models += 1

            @lru_cache(None)
            def path(x,y,h):
                # Shortest clause among red h-vertex paths starting x,y.
                if blue[x][y] or abs(x-y)+1 < h:
                    return None
                e = E[x][y]
                if not e:
                    return ()  # entire remaining interval is a red clique
                if h == 2:
                    return (e,)
                best = None
                step = 1 if x<y else -1
                for z in range(x+step, y, step):
                    tail = path(y,z,h-1)
                    if tail is not None and (best is None or len(tail)<len(best)):
                        best = tail
                        if not best:
                            break
                return None if best is None else (e,)+best

            bad = set()
            for x in range(n):
                for y in range(x+a-1,n):
                    for u,v in ((x,y),(y,x)):
                        cl = path(u,v,a)
                        if cl is not None:
                            assert cl and all(lit not in pos for lit in cl)
                            bad.add(tuple(sorted(cl)))
            path.cache_clear()
            if not bad:
                print("SURVIVOR", a, d, sizes, flush=True)
                certify(np.array(blue,dtype=bool),a)
                return "SAT",models,cuts,sat.accum_stats()["conflicts"]
            for cl in sorted(bad):
                add(cl)
            cuts += len(bad)
            yield models,cuts,sat.accum_stats()["conflicts"]

profiles = [d for d in product(range(5),repeat=4) if sum(d)==4 and d<=d[::-1]]
assert len(profiles)==19
jobs = {(a,d):search(a,d) for d in profiles for a in (8,9)}
last, done = {}, {}
start = monotonic()
while jobs and monotonic()-start < 249:
    for key in list(jobs):
        if monotonic()-start >= 249:
            break
        until = monotonic()+0.75
        try:
            while monotonic()<until:
                last[key] = next(jobs[key])
        except StopIteration as ex:
            done[key] = ex.value
            del jobs[key]
            print(key, ex.value, flush=True)
print("SUMMARY: completed",len(done),"of",2*len(profiles),flush=True)
for key in jobs:
    print("OPEN",key,last.get(key))
    jobs[key].close()
```
