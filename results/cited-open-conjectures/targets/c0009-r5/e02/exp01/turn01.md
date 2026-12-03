```python
from itertools import combinations
from math import comb
from pysat.solvers import Minisat22

bits = "00000000000111111111111111000001111111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000"
# Use the supplied lexicographic serialization verbatim.
bits = "000000000001111111111111110000011111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000"
assert len(bits) == comb(27, 2) and set(bits) == {"0", "1"}

def unpack(n, s):
    B = [[0] * n for _ in range(n)]
    for (i, j), c in zip(combinations(range(n), 2), s, strict=True):
        B[i][j] = B[j][i] = int(c)
    return B

def counts(B):
    n = len(B)
    left = right = 0
    for a, b, c, d, e, f, g, h, i in combinations(range(n), 9):
        if B[a][i]:
            continue
        if not (B[b][i] or B[b][h] or B[c][h] or B[c][g] or
                B[d][g] or B[d][f] or B[e][f]):
            left += 1
        if not (B[a][h] or B[b][h] or B[b][g] or B[c][g] or
                B[c][f] or B[d][f] or B[d][e]):
            right += 1
    cycles = sum(B[a][b] & B[b][c] & B[c][d] & B[a][d]
                 for a, b, c, d in combinations(range(n), 4))
    return left, right, cycles

W = unpack(27, bits)
base = counts(W)
print("witness: bits, blue, 9-subsets, 4-subsets, forbidden counts:",
      len(bits), bits.count("1"), comb(27, 9), comb(27, 4), base, flush=True)
assert bits.count("1") == 199 and base == (0, 0, 0)

def certify(s, gap, released):
    B = unpack(28, s)
    old = [i + (i >= gap) for i in range(27)]
    changes = [(i, j) for i, j in combinations(range(27), 2)
               if B[old[i]][old[j]] != W[i][j]]
    assert all(released in edge for edge in changes)
    cert = counts(B)
    print("candidate: gap, released old vertex, changed old edges:",
          gap, released, changes)
    print("bits:", s)
    print("bits, blue, 9-subsets, 4-subsets, forbidden counts:",
          len(s), s.count("1"), comb(28, 9), comb(28, 4), cert, flush=True)
    assert cert == (0, 0, 0)

def direct(gap):
    old = [i if i < gap else i - 1 for i in range(28)]
    clauses = {}

    def visit(lo, hi, need, low_next, path, incident):
        if need == 0:
            assert gap in path and 1 <= len(incident) <= 2
            clauses.setdefault(tuple(sorted(incident)), path)
            return
        choices = (range(lo, hi - need + 2) if low_next
                   else range(lo + need - 1, hi + 1))
        for v in choices:
            inc = incident
            if path:
                u = path[-1]
                if v == gap or u == gap:
                    inc += (1 + old[u if v == gap else v],)
                elif W[old[u]][old[v]]:
                    continue
            visit(v + 1 if low_next else lo, hi if low_next else v - 1,
                  need - 1, not low_next, path + (v,), inc)

    for low_first in (True, False):
        visit(0, 27, 9, low_first, (), ())
    for triple in combinations((i for i in range(28) if i != gap), 3):
        q = tuple(sorted((*triple, gap)))
        inc = []
        for u, v in zip(q, q[1:] + q[:1]):
            if u == gap or v == gap:
                inc.append(-1 - old[u if v == gap else v])
            elif not W[old[u]][old[v]]:
                break
        else:
            assert len(inc) == 2
            clauses.setdefault(tuple(sorted(inc)), q)

    units = {c[0] for c in clauses if len(c) == 1}
    clash = next((c for c in sorted(clauses) if len(c) == 2
                  and -c[0] in units and -c[1] in units), None)
    if gap == 0 and clash:
        print("gap 0 obstruction (negative clause, cycle, two forcing paths):",
              clash, clauses[clash], *(clauses[(-x,)] for x in clash))
    with Minisat22(bootstrap_with=list(clauses)) as solver:
        sat = solver.solve()
        model = set(solver.get_model()) if sat else set()
    s = None
    if sat:
        s = "".join(str(int(1 + old[v if u == gap else u] in model))
                    if gap in (u, v) else str(W[old[u]][old[v]])
                    for u, v in combinations(range(28), 2))
    return s, len(clauses), clash is not None

direct_results = [direct(g) for g in range(28)]
print("direct SAT gaps:", [g for g, (s, _, _) in enumerate(direct_results)
                          if s is not None])
print("distinct 2-SAT clauses by gap:", [k for _, k, _ in direct_results])
print("gaps with two positive units contradicting one negative clause:",
      [g for g, (_, _, clash) in enumerate(direct_results) if clash], flush=True)

def released_search():
    pairs = list(combinations(range(28), 2))
    edge = {p: i for i, p in enumerate(pairs, 1)}
    clauses = [[-edge[a, b], -edge[b, c], -edge[c, d], -edge[a, d]]
               for a, b, c, d in combinations(range(28), 4)]
    # D[k,i,j,0/1]: a red k-path in [i,j] starting at i/j.
    # Skipping the opposite endpoint preserves a path. Using it requires
    # a red edge and an oppositely oriented suffix in the smaller interval.
    D = {}
    nextvar = len(edge)
    for k in range(2, 10):
        for width in range(k, 29):
            for i in range(29 - width):
                j = i + width - 1
                for side in (0, 1):
                    end = []
                    if k < 9:
                        nextvar += 1
                        D[k, i, j, side] = nextvar
                        end = [nextvar]
                        if width > k:
                            inner = (i, j - 1) if side == 0 else (i + 1, j)
                            clauses.append([-D[k, *inner, side], nextvar])
                    suffix = []
                    if k > 2:
                        inner = (i + 1, j) if side == 0 else (i, j - 1)
                        suffix = [-D[k - 1, *inner, 1 - side]]
                    clauses.append([edge[i, j]] + suffix + end)

    print("released-star SAT encoding: variables, clauses:",
          nextvar, len(clauses), flush=True)
    total = 0
    with Minisat22(bootstrap_with=clauses) as solver:
        for gap in range(28):
            host = [i + (i >= gap) for i in range(27)]
            fixed = [(i, j, edge[host[i], host[j]] * (1 if W[i][j] else -1))
                     for i, j in combinations(range(27), 2)]
            for r in range(27):
                assumptions = [lit for i, j, lit in fixed if r not in (i, j)]
                assert len(assumptions) == 325
                if solver.solve(assumptions=assumptions):
                    model = set(solver.get_model())
                    s = "".join(str(int(edge[p] in model)) for p in pairs)
                    certify(s, gap, r)
                    return
                total += 1
            print("released-star gap", gap, ": 27 UNSAT; cumulative", total,
                  flush=True)
    print("released-star cases: SAT 0, UNSAT", total, flush=True)

if any(s is not None for s, _, _ in direct_results):
    gap, s = next((g, s) for g, (s, _, _) in enumerate(direct_results)
                  if s is not None)
    certify(s, gap, None)
else:
    released_search()
```
