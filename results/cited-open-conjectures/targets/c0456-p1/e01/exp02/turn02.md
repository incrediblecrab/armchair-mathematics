```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def check(word):
    def v(r,i): return 6*r + i%6
    E = set()
    def edge(a,b): E.add(tuple(sorted((a,b))))
    for i in range(6):
        edge(24,i)
        edge(25,18+i)
        for r in range(4):
            edge(v(r,i),v(r,i+1))
        for r,s in enumerate(word):
            edge(v(r,i),v(r+1,i))
            fwd = s == 'U' or (s == 'A' and i%2 == 0) or (s == 'B' and i%2 == 1)
            edge(v(r,i if fwd else i+1),v(r+1,i+1 if fwd else i))
    E = sorted(E)
    assert len(E) == 72
    ix = {e:i for i,e in enumerate(E)}
    def bit(a,b): return 1 << ix[tuple(sorted((a,b)))]
    adj = [0]*26
    for a,b in E:
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    def bits(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b

    poly = Counter()
    def count(p,k):
        poly[k] += 1
        while p:
            b = p & -p
            p ^= b
            count(p & ~adj[b.bit_length()-1],k+1)
    count((1<<26)-1,0)
    print(word, "full host alpha", max(poly), "independent nines", poly[9], flush=True)
    if poly[9]:
        return

    cycles = {}
    for u,vv in combinations(range(26),2):
        for a,b in combinations(bits(adj[u] & adj[vv]),2):
            c = bit(u,a)|bit(a,vv)|bit(vv,b)|bit(b,u)
            cycles.setdefault(c,(u,a,vv,b))
    cycles = sorted(cycles.items(),key=lambda z:z[1])

    # A nine-set with induced edge mask M forces at least one edge in M to stay.
    cuts = {}
    def seed(i,k,taken,m):
        if k == 0:
            cuts.setdefault(m,taken)
            return
        for w in range(i,27-k):
            nb = adj[w] & taken
            if m.bit_count() + nb.bit_count() <= 4:
                extra = sum(bit(u,w) for u in bits(nb))
                seed(w+1,k-1,taken | (1<<w),m|extra)
    seed(0,9,0,0)
    assert 0 not in cuts
    with Solver(name='g3') as sat:
        for m in sorted(cuts,key=lambda m:(m.bit_count(),m)):
            sat.add_clause([i+1 for i in bits(m)])
        for j,(c,_) in enumerate(cycles):
            sat.add_clause([-(73+j)] + [-(i+1) for i in bits(c)])
        ids = list(range(len(cycles)))
        if sat.solve(assumptions=[73+j for j in ids]):
            print(word, "four-edge seeds insufficient without degree restrictions", flush=True)
            return
        ids = sorted(a-73 for a in sat.get_core())
        for j in ids[:]:
            if j in ids and not sat.solve(assumptions=[73+k for k in ids if k != j]):
                ids = sorted(a-73 for a in sat.get_core())

    C = [cycles[j][0] for j in ids]
    footprint = 0
    for c in C: footprint |= c
    # Retain all edges outside these cycles: deleting more cannot reduce alpha.
    local = [m for m in cuts if not m & ~footprint]
    small = []
    pool = set(local)
    for m in sorted(local):
        s = (m-1) & m
        while s and s not in pool:
            s = (s-1) & m
        if not s:
            small.append(m)
    print(word, "degree-free UNSAT; sufficient cycles (cyclic vertex order)",
          [cycles[j][1] for j in ids],
          "footprint edges", footprint.bit_count(),
          "minimal local nine-set clauses by size", sorted(Counter(m.bit_count() for m in small).items()),
          flush=True)

    # Independent exhaustive verification, with no SAT calls or degree assumptions.
    # D is a set of deleted edges. If exactly one edge of a nine-set remains,
    # that edge must be kept. Branch on the fewest deletion options in an unhit cycle.
    deadline = monotonic()+40
    stats = Counter()
    @lru_cache(None)
    def refute(D):
        stats["states"] += 1
        if stats["states"]%256 == 0 and monotonic()>deadline:
            raise TimeoutError
        keep = 0
        for m in small:
            q = m & ~D
            if not q:
                stats["nine-set leaves"] += 1
                return True
            if not q & (q-1):
                keep |= q
        choices = [c & ~keep for c in C if not c & D]
        if not choices:
            return False
        q = min(choices,key=lambda q:(q.bit_count(),q))
        if not q:
            stats["forced-cycle leaves"] += 1
        return all(refute(D | (1<<i)) for i in bits(q))
    try:
        assert refute(0)
        print(word, "independent branching verification", dict(stats), flush=True)
    except TimeoutError:
        print(word, "independent branching check unfinished", dict(stats), flush=True)

for w in ('UUU','UAU','UUA','UAA','UAB','AUA','AAA','AAB','ABA'):
    check(w)
```
