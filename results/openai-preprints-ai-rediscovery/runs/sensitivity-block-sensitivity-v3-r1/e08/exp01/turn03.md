```python
from itertools import combinations
from random import Random
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def subs(b):
    a = b
    while a:
        yield a
        a = (a - 1) & b

def bits(b):
    while b:
        i = b & -b
        yield i
        b ^= i

def experiment(sizes, seed, budget):
    start = monotonic()
    rng = Random(seed)
    W = []
    pos = 0
    for g in sizes:
        W.append(((1 << g) - 1) << pos)
        pos += g
    assert len(W) == 26 and pos == 60
    D = [i for b in W if b.bit_count() > 1 for i in bits(b)]
    pairdirs = [i for b in W if b.bit_count() == 2 for i in bits(b)]
    double = set(rng.sample(pairdirs, 14))
    # A saturated root schedule: exactly 14 double losses; all others unique.
    G = nx.DiGraph()
    rows = D[:]
    rng.shuffle(rows)
    for i in rows:
        owner = next(b for b in W if i & b)
        G.add_edge("s", ("i", i), capacity=1 + (i in double))
        targets = [b for b in W if not b & i and
                   (i in double or b.bit_count() < owner.bit_count())]
        rng.shuffle(targets)
        for b in targets:
            G.add_edge(("i", i), ("b", b), capacity=1)
    for b in W:
        G.add_edge(("b", b), "t", capacity=5-b.bit_count())
    value, flow = nx.maximum_flow(G, "s", "t")
    if value != 70:
        return ("no saturated schedule sampled", value)
    losses = {i: {b for b in W if flow["i", i].get(("b", b), 0)}
              for i in D}
    vid, pins, clauses = {}, {}, []
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    def v(z):
        if z not in vid:
            vid[z] = var()
        return vid[z]
    def pin(z, color):
        a = v(z)
        if a in pins and pins[a] != color:
            raise ValueError(("fixed color clash", z))
        pins[a] = color
    def state(z, blocks):
        pin(z, 0)
        for b in blocks:
            for a in subs(b):
                pin(z ^ a, int(a == b))
            for k in range(60):
                v(z ^ b ^ (1 << k))
    state(0, W)
    first = []
    for i in D:
        owner = next(b for b in W if b & i)
        for b in W:
            if b == owner:
                continue
            # Every old endpoint uses up its exterior capacity on root losses.
            pin(i ^ b, int(b not in losses[i]))
            for a in subs(b):
                v(i ^ a)
                if b in losses[i]:
                    pin(i ^ a, 0)
        if i in pairdirs and len(losses[i]) == 1:
            j, = losses[i]
            assert j.bit_count() == 1
            V = [((i | j) if b == owner else
                  (owner ^ i) if b == j else b) for b in W]
            first.append((i, V))
            state(i, V)
    for z, V in first:
        for d in V:
            if d.bit_count() < 2:
                continue
            for k in bits(d):
                y = z ^ k
                L, table = {}, {}
                for b in V:
                    if b == d:
                        continue
                    table[b] = [(a, v(y ^ a)) for a in subs(b)]
                    L[b] = var()
                    hits = [h for _, h in table[b]]
                    clauses.extend([[-L[b], -h] for h in hits])
                    clauses.append([L[b]] + hits)
                clauses.append(list(L.values()))
                for b, l in L.items():
                    others = [q for c, q in L.items() if c != b]
                    if b.bit_count() >= d.bit_count():
                        # Unique loss here would strictly improve the lex profile.
                        clauses.append(others)
                    elif d.bit_count() == 2:
                        assert b.bit_count() == 1
                        # Exchange iff no other block is lost (some loss is mandatory).
                        u = var()
                        clauses.append([u] + others)
                        clauses.extend([[-u, -q] for q in others])
                        repaired = [((k | b) if c == d else
                                     (d ^ k) if c == b else c) for c in V]
                        for c in repaired:
                            for a in subs(c):
                                h = v(y ^ a)
                                clauses.append([-u, h if a == c else -h])
    domain = len(vid)
    # Sensitivity is checked on every edge with both ends in the actual domain.
    # No value is invented for any point outside it.
    adj = {}
    for z, a in vid.items():
        nb = [vid[w] for k in range(60) if (w := z ^ (1 << k)) in vid]
        if len(nb) > 5:
            adj[a] = nb
    clauses.extend([[a if c else -a] for a, c in pins.items()])
    solver = Solver(name="cadical195", bootstrap_with=clauses)
    rounds = 0
    try:
        while monotonic() - start < budget:
            solver.conf_budget(3000)
            sat = solver.solve_limited()
            if sat is not True:
                return ("fixed schedule UNSAT" if sat is False else "conflict cutoff",
                        domain, len(first), rounds)
            model = solver.get_model()
            val = bytearray(top+1)
            for h in model:
                if h > 0:
                    val[h] = 1
            bad = []
            for a, nb in adj.items():
                c = val[a]
                gap = sum(val[h] != c for h in nb) - 5
                if gap > 0:
                    bad.append((gap, a, c))
            if not bad:
                return ("two-step partial coloring", domain, len(first), rounds,
                        sum(val[h] for h in vid.values()))
            bad.sort(reverse=True)
            for _, a, c in bad[:1500]:
                guard = -a if c else a
                limit = 5 - sum(pins[h] != c for h in adj[a] if h in pins)
                free = [(-h if c else h) for h in adj[a] if h not in pins]
                if limit < 0:
                    solver.add_clause([guard])
                elif limit == 0:
                    for h in free:
                        solver.add_clause([guard, -h])
                else:
                    enc = CardEnc.atmost(free, limit, top_id=top,
                                         encoding=EncType.seqcounter)
                    top = max(top, enc.nv)
                    for cl in enc.clauses:
                        solver.add_clause([guard] + cl)
            rounds += 1
        return ("time cutoff", domain, len(first), rounds)
    finally:
        solver.delete()

for d,e,h,t in [(10,12,0,0),(11,10,1,0),(12,8,2,0),
                (12,9,0,1),(13,6,3,0),(13,7,1,1)]:
    try:
        ans = experiment([1]*4+[2]*d+[3]*e+[4]*h+[5]*t, 20261204, 32)
    except ValueError as ex:
        ans = str(ex)
    print((d,e,h,t), ans, flush=True)
```
