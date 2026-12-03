```python
from itertools import permutations
from collections import Counter
from math import comb
from time import monotonic

# A densest fiber of a two-, three-, or four-coordinate missing trace
# has at least 29, 13, or 6 members, respectively, at N=86. Enumerate
# maximal containers of those fibers, not just uniform-layer containers.
def containers(m, floor, seconds):
    start = monotonic()
    V = sorted(range(1 << m), key=lambda a: (abs(2*a.bit_count()-m), a))
    W = len(V)
    adj = [sum(1 << j for j,b in enumerate(V) if (a&b) not in (a,b)) for a in V]
    chains = [[0]]
    for i in range(m):
        nxt = []
        for c in chains:
            nxt.append(c + [c[-1] | (1 << i)])
            if len(c)>1:
                nxt.append([a | (1 << i) for a in c[:-1]])
        chains = nxt
    idx = {a:i for i,a in enumerate(V)}
    def perm(a,p):
        return sum(1 << p[i] for i in range(m) if a>>i&1)
    import random
    rng = random.Random(23151)
    covers = []
    for _ in range(7):
        p = list(range(m))
        rng.shuffle(p)
        covers.append([sum(1 << idx[perm(a,p)] for a in c) for c in chains])
    h = Counter()
    types = Counter()
    nodes = 0
    def bk(F,P,X):
        nonlocal nodes
        nodes += 1
        if nodes % 8192 == 0 and monotonic()-start > seconds:
            raise TimeoutError
        n = len(F)
        if n + P.bit_count() < floor:
            return
        if not P:
            if not X:
                h[n] += 1
                types[tuple(sorted(Counter(a.bit_count() for a in F).items()))] += 1
            return
        if n + P.bit_count() > floor and any(n+sum(bool(c&P) for c in cs)<floor for cs in covers):
            return
        y = P|X
        best = P
        while y:
            b = y & -y
            y -= b
            z = P & ~adj[b.bit_length()-1]
            if z.bit_count()<best.bit_count():
                best=z
                if not best:
                    return
                if best.bit_count()==1:
                    break
        while best:
            b = best & -best
            best -= b
            i = b.bit_length()-1
            bk(F+(V[i],),P&adj[i],X&adj[i])
            P -= b
            X |= b
            if n+P.bit_count()<floor:
                break
    complete = True
    try:
        bk((),(1<<W)-1,0)
    except TimeoutError:
        complete = False
    print("core",m,"dense threshold",floor,"complete",complete,"nodes",nodes,
          "container sizes",sorted(h.items()),"rank profiles",len(types),
          "elapsed",round(monotonic()-start,2),flush=True)
    if complete and len(types)<=40:
        print("rank profiles",sorted(types.items()),flush=True)
for m,f,t in [(5,6,8),(6,13,35),(7,29,100)]:
    containers(m,f,t)
```
