```python
from itertools import combinations, permutations
from time import monotonic
from tempfile import mkstemp
import os
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
ALL = 8191
words = np.arange(8192, dtype=np.uint16)
wt = np.array([i.bit_count() for i in range(8192)], dtype=np.uint8)
middle = (wt >= 6) & (wt <= 8)

def compatible(a, b):
    return (a & b) not in (0, a, b)

def valid(rows):
    if len(set(rows)) != len(rows):
        return False
    edges = [a ^ b for a, b in combinations(rows, 2)]
    return all(compatible(a, b) for a, b in combinations(edges, 2))

def column_key(zsets):
    return bytes(sorted(sum(((s >> j) & 1) << i for i, s in enumerate(zsets))
                        for j in range(13)))

# Representatives under coordinate permutations and permutations of the
# chosen neighbors. zsets are the five-element zero sets, not row supports.
five = [i for i in range(8192) if i.bit_count() == 5]
stars = [()]
for k in range(1, 6):
    tables = [bytes(sum(((j >> p[i]) & 1) << i for i in range(k))
                    if j < 1 << k else j for j in range(256))
              for p in permutations(range(k))]
    seen, nxt = set(), []
    for old in stars:
        for s in five:
            if not all((s & t).bit_count() in (1, 2) for t in old):
                continue
            z = old + (s,)
            key = column_key(z)
            if key in seen:
                continue
            seen.update(bytes(sorted(key.translate(t))) for t in tables)
            if valid((0,) + tuple(ALL ^ t for t in z)):
                nxt.append(z)
    stars = nxt
    print("star size, admissible orbits:", k, len(stars), flush=True)

fd, path = mkstemp(prefix="binary13-stars-", suffix=".npy")
os.close(fd)
np.save(path, np.array(stars, dtype=np.uint16))
print("star catalogue:", path, flush=True)

def extension_graph(base):
    edges = [a ^ b for a, b in combinations(base, 2)]
    allowed = middle.copy()
    for b in edges:
        meet = words & b
        allowed &= (meet != 0) & (meet != words) & (meet != b)
    # Every edge from a new row has to be compatible with every base edge.
    cand = words[np.logical_and.reduce([allowed[words ^ a] for a in base])]
    adj = allowed[cand[:, None] ^ cand[None, :]]
    # Check the other two pairings of each quartet with two new rows.
    for a, b in combinations(base, 2):
        u, v = (cand ^ a)[:, None], (cand ^ b)[None, :]
        meet = u & v
        ok = (meet != 0) & (meet != u) & (meet != v)
        adj &= ok & ok.T
    return list(map(int, cand)), adj

def independent_clique_check(adj, need):
    # At every node, each greedy independent color class supplies at most
    # one vertex to a clique. Branch on every vertex not pruned by that bound.
    n = len(adj)
    nb = [int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
          for row in adj]
    def visit(pool, left):
        if left <= 0:
            return True
        if pool.bit_count() < left:
            return False
        rest, order, bounds, color = pool, [], [], 0
        while rest:
            color += 1
            avail = rest
            while avail:
                bit = avail & -avail
                i = bit.bit_length() - 1
                order.append(i)
                bounds.append(color)
                rest ^= bit
                avail &= ~bit & ~nb[i]
        for i, bound in zip(reversed(order), reversed(bounds)):
            if bound < left:
                break
            if visit(pool & nb[i], left - 1):
                return True
            pool ^= 1 << i
        return False
    return visit((1 << n) - 1, need)

done = relaxed_unsat = independently_checked = 0
sizes, survivors = [], []
for idx, z in enumerate(stars):
    if monotonic() - start > 240:
        break
    base = (0,) + tuple(ALL ^ t for t in z)
    cand, adj = extension_graph(base)
    n, need = len(cand), 11
    sizes.append(n)
    if n < need:
        sat = False
    else:
        ii, jj = np.where(np.triu(~adj, 1))
        cnf = [[-int(i)-1, -int(j)-1] for i, j in zip(ii, jj)]
        cnf.extend(CardEnc.atleast(list(range(1, n+1)), bound=need,
                                   encoding=EncType.seqcounter).clauses)
        with Solver(name="g4", bootstrap_with=cnf) as solver:
            sat = solver.solve()
            if sat:
                pos = set(solver.get_model())
                trial = base + tuple(c for i, c in enumerate(cand, 1) if i in pos)[:need]
                if valid(trial):
                    print("VERIFIED COMBINATORIAL COUNTEREXAMPLE:", trial, flush=True)
                    break
    if not sat:
        relaxed_unsat += 1
        assert not independent_clique_check(adj, need)
        independently_checked += 1
    else:
        survivors.append(idx)
    done += 1

print("middle case: processed / catalogue:", done, "/", len(stars))
print("relaxed UNSAT / independently checked:", relaxed_unsat, independently_checked)
print("remaining SAT orbit indices (first 40):", survivors[:40], "count:", len(survivors))
if sizes:
    print("candidate count min/max:", min(sizes), max(sizes))
print("elapsed seconds:", round(monotonic() - start, 2))
```
