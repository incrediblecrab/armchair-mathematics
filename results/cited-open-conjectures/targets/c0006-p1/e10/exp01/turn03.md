```python
from itertools import combinations, chain
from collections import Counter
from math import comb
from time import monotonic
import base64, zlib
import numpy as np
from pysat.solvers import Minisat22

packed = (
    "eNp1l0GSwjAQA+/7mjiOE/7/MpyNgRmN+kg1jZCjcsG4zus8r9frtW1ba23f9977cYxj/LW+9/nymK/GOOe7rud9rW3E2qTMqjfT12dW78fYc3k/Zrzr5LwvY8/mfVnx7qOlvMDYM3mBGY/7BcaezbP95kDSJqKnjL2cp6x6fi/K2HN5fi+L2fNUxp7N4/OEvShjz+TBXhbjfrCXzGye7zch7kUYe5InrHqwF2HsuTzYy8P8eQpjz+bxedJehLFn8mgvD+N+tJfEbJ7rNw6+XwpjL+UVVj27l8LYc3l2Lx/mzrMw9mwen6ffS2HsmTy/lw/jfn4vwmye78f3S2HsSR7fL4vBXvh+EebyYC98vxTGns3j86S98P0izOTRXvh+KYw9mxf79fE/o7yU+at3Ksz6TuzOYRa9uBTNU8ZezlOWvHCSJU8Ye5InLHhpKZJXGHspr7Dkcb/C2JO82m+E/0fPp/3+HyEbB7E7h5n15tfAvMXYg7zF1JsQ+0XGXs2LzHrQLzL2IM/2u+8G6pcZe5qXmfVsv8zYgzzox88vM/ZqHj+/xaAfP7/IIO/b7w1TWUe0"
)
words = zlib.decompress(base64.b64decode(packed)).decode().splitlines()
assert len(words) == 152 and words[0] == "576766788800011122233344545"
V = range(27)
edges = list(combinations(V, 2))
idx = {e: n for n, e in enumerate(edges, 1)}
clock = monotonic()

def subsets(t):
    return np.fromiter(chain.from_iterable(combinations(V, t)), dtype=np.uint8,
                       count=t*comb(27,t)).reshape(-1,t).T.copy()

A,B,C,D,E = subsets(5)
a,b,c,d,e,f,g = subsets(7)
records = []
seen = set()
seed_counts = Counter()
for word in words:
    w = np.array(list(map(int, word)), dtype=int)
    red = ~np.isin((w[:, None] - w) % 9, [0,1,8])
    nc = int((red[A,B] & red[B,C] & red[C,D] & red[D,E] & red[A,E]).sum())
    hits = np.flatnonzero(~(red[a,g] | red[b,g] | red[b,f] |
                            red[c,f] | red[c,e] | red[d,e]))
    seed_counts[nc, len(hits)] += 1
    assert len(hits) == 4
    paths = [sum(1 << int(col[h]) for col in (a,b,c,d,e,f,g)) for h in hits]
    mask = sum(1 << k for k, (i,j) in enumerate(edges) if red[i,j])
    assert mask not in seen
    seen.add(mask)
    records.append((word, mask, paths, []))
print("distinct seed census (red MC5, blue AP7):", dict(seed_counts), flush=True)

formula = [[-idx[i,j], -idx[j,k], -idx[k,l], -idx[l,m], -idx[i,m]]
           for i,j,k,l,m in combinations(V,5)]
# Growing the path outwards alternates the end being added. At length 7
# the first vertex is the left endpoint, i.e. the standard orientation.
prev = {edge: -x for edge,x in idx.items()}
top = len(edges)
for t in range(3,8):
    nxt = {}
    for i,j in edges:
        if j-i < t-1:
            continue
        tail = []
        if t < 7:
            top += 1
            nxt[i,j] = top
            tail = [top]
        for h in range(i+1,j):
            child = (h,j) if t % 2 else (i,h)
            if child in prev:
                formula.append([idx[i,j], -prev[child], *tail])
    prev = nxt
edit = [top+1+i for i in V]

def verify(mask):
    R = {(i,j): bool((mask >> k) & 1) for k,(i,j) in enumerate(edges)}
    nc = sum(R[i,j] and R[j,k] and R[k,l] and R[l,m] and R[i,m]
             for i,j,k,l,m in combinations(V,5))
    npth = sum(not (R[i,o] or R[j,o] or R[j,n] or R[k,n] or R[k,m] or R[l,m])
               for i,j,k,l,m,n,o in combinations(V,7))
    return nc, npth

for size in (2,3):
    choices = [(s, sum(1 << v for v in s)) for s in combinations(V,size)]
    eligible_hist = Counter()
    direct = inferred = 0
    for number,(word, seed, paths, cores) in enumerate(records, 1):
        gates = [[edit[i], edit[j], x if (seed >> (x-1)) & 1 else -x]
                 for (i,j), x in idx.items()]
        eligible = 0
        with Minisat22(bootstrap_with=formula) as sat:
            sat.append_formula(gates)
            for S, m in choices:
                if not all(m & p for p in paths):
                    continue
                eligible += 1
                if any(not (m & core) for core in cores):
                    inferred += 1
                    continue
                locks = [-edit[v] for v in V if v not in S]
                if sat.solve(assumptions=locks):
                    model = set(sat.get_model())
                    mask = sum(1 << (x-1) for x in idx.values() if x in model)
                    changed = [edge for k,edge in enumerate(edges) if ((seed^mask) >> k)&1]
                    assert all(i in S or j in S for i,j in changed)
                    counts = verify(mask)
                    print("SAT seed:", word, "editable vertices (1-based):", [v+1 for v in S],
                          "changed edges:", len(changed), "lex red mask, first pair bit 0:", hex(mask),
                          "independent red MC5/80730 and blue AP7/888030:", counts, flush=True)
                    assert counts == (0,0)
                    raise SystemExit(0)
                direct += 1
                core_lits = sat.get_core()
                if core_lits is None:
                    core_lits = locks
                assert set(core_lits) <= set(locks)
                core = sum(1 << (-lit-edit[0]) for lit in core_lits)
                cores[:] = [old for old in cores if old & core != core]
                cores.append(core)
        eligible_hist[eligible] += 1
        if number % 38 == 0:
            print("size", size, "masks finished", number, "elapsed", round(monotonic()-clock, 1),
                  flush=True)
    total = sum(k*n for k,n in eligible_hist.items())
    assert total == direct + inferred
    print("SIZE", size, "total mask/set pairs", len(words)*len(choices),
          "ruled out by untouched path", len(words)*len(choices)-total,
          "hitting sets", total, "direct UNSAT", direct, "prior-core UNSAT", inferred,
          "eligible-count histogram", sorted(eligible_hist.items()), flush=True)
```
