```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import hashlib
import networkx as nx

# Stateless verifier. The CNF generator and the literal proof b"0\n" are
# retained here in the transcript, not in an ephemeral sandbox directory.
V = range(12)
ALL, X, Y = 4095, 63, 4032
bits = [tuple(i for i in V if m & (1 << i)) for m in range(4096)]
seps = [(1 << i) | (1 << j) for i, j in combinations(V, 2)]
pc = int.bit_count

@lru_cache(None)
def component_types(m):
    if not m:
        return [(0, 1, ()), (1, 0, (0,))]
    types = set()
    for g in nx.nonisomorphic_trees(m + 1):
        if m + sum(d == 1 for _, d in g.degree) > 7:
            continue
        colors = nx.bipartite.color(g)
        for side in (0, 1):
            t = [i for i in g if colors[i] == side]
            c = [i for i in g if colors[i] != side]
            rows = min(tuple(sorted(sum(1 << j for j, v in enumerate(p) if v in g[i])
                                    for i in t)) for p in permutations(c))
            types.add((len(t), len(c), rows))
    return sorted(types)

def skeletons():
    for h in (10, 9):
        for sizes in combinations_with_replacement(range(6), 12-h):
            if sum(sizes) != h:
                continue
            for parts in product(*(component_types(m) for m in sizes)):
                if any(parts[i] > parts[i+1] and sizes[i] == sizes[i+1]
                       for i in range(len(parts)-1)):
                    continue
                if tuple(map(sum, zip(*[(t, c) for t, c, _ in parts]))) != (6, 6):
                    continue
                off, rows = 0, []
                for t, c, rs in parts:
                    rows.extend(r << off for r in rs)
                    off += c
                yield tuple(rows)

def rect(a, b):
    return sum(b << (12*i) for i in bits[a])

def close(lo, hi, constraints):
    # Every completion must contain lo, be contained in hi, and meet
    # a <= popcount(arcs & group) <= b for each constraint.
    while True:
        old = lo, hi
        for g, a, b in constraints:
            p, q = g & hi, g & lo
            if pc(p) < a or pc(q) > b:
                return None
            if pc(p) == a:
                lo |= p
            if pc(q) == b:
                hi &= ~(g ^ q)
            if lo & ~hi:
                return None
        if old == (lo, hi):
            return old

def domains(rows):
    E = [(i+6, j) for i in range(6) for j in bits[rows[i]]]
    h = len(E)
    G = [set() for i in V]
    for i, j in E:
        G[i].add(j)
        G[j].add(i)
    def B(root, blocked):
        seen = {root, blocked}
        queue = [root]
        for x in queue:
            for y in sorted(G[x] - seen):
                seen.add(y)
                queue.append(y)
        return len(queue) + sum(len(G[x]) == 1 for x in queue)
    heavy = sum(1 << (12*i+j) for i, j in E)
    hi = heavy | sum(1 << (12*i+j) for i in V for j in V
                     if i != j and not (i >= 6 and j < 6))
    gs = []
    for i in V:
        gs.append((rect(1 << i, ALL), 3 + (i >= 6), 3 if i < 6 else h-5))
        gs.append((rect(ALL, 1 << i), 3 + (i < 6), 3 if i >= 6 else h-5))
    gs.append((rect(X, Y), 3, h-6))
    if h == 9:
        gs.extend((rect(1 << i, Y), 0, 1) for i in bits[X])
        gs.extend((rect(X, 1 << j), 0, 1) for j in bits[Y])
    D = []
    for u, v in E:
        U, J = 1 << u, 1 << v
        ee = rect(U, J)
        d = []
        lower, upper = 1+B(u, v), 9-B(v, u)
        for l in range(4096):
            if not (lower <= pc(l) <= upper and l & U and not l & J):
                continue
            for s in seps:
                if s & (l | J):
                    continue
                r = ALL ^ l ^ s
                ban = rect(l, r) ^ ee
                if ban & heavy:
                    continue
                local = [(rect(l ^ U, 1 << j), 1, 12) for j in bits[s | U]]
                local.extend((rect(1 << i, r ^ J), 1, 12) for i in bits[s | J])
                res = close(heavy, hi & ~ban, gs + local)
                if res is not None:
                    d.append((l, r, *res))
        D.append(d)
    return E, D, gs

def indices(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def kernel(rows):
    E, D, gs = domains(rows)
    n = len(E)
    # Positive clauses: some cut must be selected for each heavy arc.
    ids, top = [], 0
    for d in D:
        ids.append(list(range(top+1, top+1+len(d))))
        top += len(d)
    cnf = [p.copy() for p in ids]
    if any(not p for p in ids):
        return top, cnf, 'single', [next(i for i in range(n) if not ids[i])]
    supports = {}
    def materialize(i, j):
        if (i, j) in supports:
            return
        a = [0]*len(D[i])
        b = [0]*len(D[j])
        for x, (l, r, lo, hi) in enumerate(D[i]):
            for y, (l2, r2, lo2, hi2) in enumerate(D[j]):
                if ((E[i][1] == E[j][1] and l & l2) or
                    (E[i][0] == E[j][0] and r & r2) or lo & ~hi2 or lo2 & ~hi):
                    continue
                if close(lo | lo2, hi & hi2, gs) is not None:
                    a[x] |= 1 << y
                    b[y] |= 1 << x
        supports[i, j], supports[j, i] = a, b
    # Valid support clause: choosing x on i requires choosing one of its
    # compatible partitions on j. Emit only clauses used for the refutation.
    def emit(i, j, deleted):
        for x in indices(deleted):
            cnf.append([-ids[i][x]] + [ids[j][y] for y in indices(supports[i,j][x])])
    full = [(1 << len(d))-1 for d in D]
    for i, j in combinations(range(n), 2):
        materialize(i, j)
        if not any(supports[i,j]):
            emit(i, j, full[i])
            return top, cnf, 'pair', [(i,j)]
    live, steps = full[:], []
    while all(live):
        best = None
        for (i,j), s in sorted(supports.items()):
            dead = sum(1 << x for x in indices(live[i]) if not s[x] & live[j])
            if dead:
                score = (dead == live[i], pc(dead), -i, -j)
                if best is None or score > best[0]:
                    best = score, i, j, dead
        if best is None:
            raise RuntimeError(('unresolved kernel', rows))
        _, i, j, dead = best
        emit(i, j, dead)
        live[i] ^= dead
        steps.append((i,j,pc(dead)))
    return top, cnf, 'propagation', steps

def check_rup(top, cnf, proof):
    # Independent generic DIMACS/RUP check, unaware of digraphs or supports.
    assert proof == b'0\n'
    values = [0]*(top+1)
    while True:
        changed = False
        for c in cnf:
            unit = 0
            for lit in c:
                v = values[abs(lit)] * (1 if lit > 0 else -1)
                if v == 1:
                    break
                if v == 0:
                    if unit:
                        break
                    unit = lit
            else:
                if not unit:
                    return True
                values[abs(unit)] = 1 if unit > 0 else -1
                changed = True
        if not changed:
            return False

types = Counter()
digest = hashlib.sha256()
proof = b'0\n'
for i, rows in enumerate(skeletons()):
    top, cnf, typ, steps = kernel(rows)
    assert check_rup(top, cnf, proof), ('invalid proof', rows)
    data = ('p cnf %d %d\n' % (top,len(cnf)) +
            ''.join(' '.join(map(str,c))+' 0\n' for c in cnf)).encode('ascii')
    digest.update(data)
    types[typ] += 1
    print(i, rows, typ, steps, 'vars/clauses', (top,len(cnf)), flush=True)
print('checked', sum(types.values()), dict(types),
      'sha256(concatenated DIMACS in printed order)', digest.hexdigest(),
      'proof for EACH formula, exact bytes:', repr(proof))
```
