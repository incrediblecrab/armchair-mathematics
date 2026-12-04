```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Vertex 4*i+j: class i in A,B,C,D; j=0,1 positive, j=2,3 negative.
V = range(16)
T = {(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)}
out = [
    {v for v in V if u // 4 != v // 4 and
     (((u // 4, v // 4) in T) == ((u % 4 < 2) == (v % 4 < 2)))}
    for u in V
]
assert all(len(out[u]) == sum(u in out[v] for v in V) == 6 for u in V)
parts = [range(4*i, 4*i+4) for i in range(5)]
core4 = sum(
    all(w[(i+1) % 4] in out[w[i]] for i in range(4))
    for a, b, c, d in product(*parts[:4])
    for tail in permutations((b, c, d))
    for w in [(a,) + tail]
)
print("Simply balanced core cycles, up to rotation:", core4)

pairs4 = list(combinations(range(4), 2))

@cache
def completions(cap):
    if not any(cap):
        return 1
    if 2 * max(cap) > sum(cap):
        return 0
    total = 0
    for i, j in pairs4:
        if cap[i] and cap[j]:
            nxt = list(cap)
            nxt[i] -= 1
            nxt[j] -= 1
            total += completions(tuple(sorted(nxt)))
    return total

print("Labeled regular completions before forbidding cycles:", completions((8,)*4))

# Store every realizable ordered endpoint pair for each exact path vertex set.
ends = defaultdict(set)
npaths = Counter()
classmask = [15 << (4*(v//4)) for v in V]

def visit(start, last, mask):
    ends[mask].add(16*start + last)
    npaths[mask] += 1
    if mask.bit_count() == 7:  # the complementary path must be nonempty
        return
    for v in out[last]:
        if not (mask >> v & 1) and (mask & classmask[v]).bit_count() < 2:
            visit(start, v, mask | (1 << v))

for v in V:
    visit(v, v, 1 << v)

signatures = set()
pair_counts = Counter()
for blocks in product(*(combinations(p, 2) for p in parts[:4])):
    U = sum(1 << v for block in blocks for v in block)
    p = (U-1) & U
    while p:
        q = U ^ p
        if p < q and p in ends and q in ends:
            pair_counts[min(p.bit_count(), q.bit_count())] += npaths[p]*npaths[q]
            for i in ends[p]:
                for j in ends[q]:
                    signatures.add((i, j) if i < j else (j, i))
        p = (p-1) & U

print("Unordered path pairs by smaller path's vertex count:", sorted(pair_counts.items()))
print("Distinct endpoint signatures:", len(signatures))
print("Distinct cycle-forbidding clauses:", 12*len(signatures), flush=True)

def x(v, e):
    return 1 + 4*v + e  # true means v -> fifth-class vertex e

base = []
top = 64
for lits, bound in (
    [([x(v, e) for e in range(4)], 2) for v in V] +
    [([x(v, e) for v in V], 8) for e in range(4)]
):
    enc = CardEnc.equals(lits=lits, bound=bound, top_id=top, encoding=EncType.seqcounter)
    base.extend(enc.clauses)
    top = enc.nv

with Solver(name="g4", bootstrap_with=base) as solver:
    assert solver.solve(), "Margin constraints alone must be satisfiable"
    columns = list(permutations(range(4), 2))
    for i, j in sorted(signatures):
        a, b = divmod(i, 16)
        c, d = divmod(j, 16)
        for e, f in columns:
            # Forbid e -> a ... b -> f -> c ... d -> e.
            solver.add_clause([x(a, e), -x(b, f), x(c, f), -x(d, e)])
    sat = solver.solve()
    print("Regular completion without a 2-balanced cycle:", "SAT" if sat else "UNSAT")
    model = set(solver.get_model()) if sat else None

if sat:
    rows = [[int(x(v, e) in model) for e in range(4)] for v in V]
    print("Attachment matrix:", ["".join(map(str, row)) for row in rows])
    full = [s.copy() for s in out] + [set() for _ in range(4)]
    for v in V:
        for e, bit in enumerate(rows[v], 16):
            if bit:
                full[v].add(e)
            else:
                full[e].add(v)
    assert all(len(full[v]) == sum(v in s for s in full) == 8 for v in range(20))

    def hamiltonian(w):
        pred = [sum(1 << i for i, u in enumerate(w) if v in full[u]) for v in w]
        dp = [0]*1024  # possible last vertices of a path rooted at w[0]
        dp[1] = 1
        for mask in range(3, 1024, 2):
            rem = mask ^ 1
            while rem:
                b = rem & -rem
                if dp[mask ^ b] & pred[b.bit_length()-1]:
                    dp[mask] |= b
                rem ^= b
        return bool(dp[-1] & pred[0])

    hits = sum(hamiltonian(sum(blocks, ()))
               for blocks in product(*(combinations(p, 2) for p in parts)))
    print("Independently verified Hamiltonian subsets:", hits, "of", 6**5)
    assert hits == 0
```
