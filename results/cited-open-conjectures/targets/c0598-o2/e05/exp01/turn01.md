```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

print("Local classification sources:", sorted(
    str(p) for p in Path(".").glob("*") if p.is_file() and
    any(s in p.name.lower() for s in ("turcotte", "yvon", "robertson", "4-cop", "four-cop", ".pdf"))
))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def adjacency(n, edges):
    A = [0] * n
    for i, j in edges:
        assert i != j
        A[i] |= 1 << j
        A[j] |= 1 << i
    return A

def paths(A, k):
    def extend(path, available):
        if len(path) == k:
            yield tuple(path)
            return
        x = path[-1]
        for y in bits(A[x] & available):
            yield from extend(path + [y], available & ~A[x] & ~(1 << y))
    for x in range(len(A)):
        yield from extend([x], ((1 << len(A)) - 1) ^ (1 << x))

def fixed_point(A, k):
    n = len(A)
    full = (1 << n) - 1
    B = [a | 1 << i for i, a in enumerate(A)]
    placements = list(combinations_with_replacement(range(n), k))
    index = {C: i for i, C in enumerate(placements)}
    S, moves = [], []
    for C in placements:
        safe = full
        for x in C:
            safe &= ~B[x]
        S.append(safe)
        moves.append({index[tuple(sorted(d))] for d in product(*(bits(B[x]) for x in C))})
    trace = []
    while True:
        trace.append(sum(m.bit_count() for m in S))
        reach = []
        for m in S:
            u = 0
            for x in bits(m):
                u |= B[x]
            reach.append(u)
        T = []
        for m, dest in zip(S, moves):
            for d in dest:
                m &= reach[d]
                if not m:
                    break
            T.append(m)
        if T == S:
            return trace, sum(bool(m) for m in S), len(S), min(m.bit_count() for m in S)
        S = T

# Reconstruct the Robertson graph as a (4,5)-cage of order 19.
# Fix the radius-two tree of vertex 0; vertices 17 and 18 lie outside it.
n = 19
pool = IDPool()
e = {(i,j): pool.id((i,j)) for i,j in combinations(range(n), 2)}
def E(i,j):
    return e[tuple(sorted((i,j)))]
tree = {(0,i) for i in range(1,5)}
tree |= {(i,j) for i in range(1,5) for j in range(5+3*(i-1), 8+3*(i-1))}
with Solver(name="g4") as s:
    for (i,j), v in e.items():
        if i < 5:
            s.add_clause([v if (i,j) in tree else -v])
    # Vertex 17 meets at least three different branches; permute their labels.
    for j in (5,8,11):
        s.add_clause([E(17,j)])
    for i in range(n):
        s.append_formula(CardEnc.equals([E(i,j) for j in range(n) if i != j],
                                        bound=4, vpool=pool, encoding=EncType.seqcounter).clauses)
    for i,j,k in combinations(range(n),3):
        s.add_clause([-E(i,j),-E(j,k),-E(k,i)])
    for i,j,k,l in combinations(range(n),4):
        for a,b,c in ((j,k,l),(j,l,k),(k,j,l)):
            s.add_clause([-E(i,a),-E(a,b),-E(b,c),-E(c,i)])
    assert s.solve()
    model = set(s.get_model())
R_edges = [ij for ij,v in e.items() if v in model]
R = adjacency(n, R_edges)
assert all(m.bit_count() == 4 for m in R)
assert all((R[i] & R[j]).bit_count() <= 1 and
           (not (R[i] >> j & 1) or not (R[i] & R[j]))
           for i,j in combinations(range(n),2))
RP = [p for p in paths(R,6) if p[0] < p[-1]]
p = RP[0]
print("Robertson edges:", R_edges)
print("Robertson induced P6 vertex sets:", len(RP), "witness:", p,
      "induced edges by positions:", [(i,j) for i,j in combinations(range(6),2) if R[p[i]] >> p[j] & 1])
print("Robertson three-cop fixed point (state counts, covered openings, total, min starts):",
      fixed_point(R,3))

# Smallest possible residual: Petersen as the disjointness graph on pairs.
labels = list(combinations(range(5),2))
P = adjacency(10, [(i,j) for i,j in combinations(range(10),2)
                   if set(labels[i]).isdisjoint(labels[j])])
print("Petersen labels:", labels)
print("Petersen induced P6 count:", sum(1 for _ in paths(P,6))//2,
      "two-cop fixed point:", fixed_point(P,2))
# x=10 is a neighbor of the root v=11. This is the entire induced
# subgraph on the core, x, and v, independent of all later attachments.
allowed = []
for m in range(1024):
    A = [a | (((m >> i) & 1) << 10) for i,a in enumerate(P)] + [m | (1 << 11), 1 << 10]
    if next(paths(A,6), None) is None:
        allowed.append(m)
print("P6-compatible single-neighbor masks by size:",
      sorted(Counter(m.bit_count() for m in allowed).items()))
print("Compatible masks of minimum positive size:",
      [m for m in allowed if m.bit_count() == min(z.bit_count() for z in allowed if z)])
```
