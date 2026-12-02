```python
from itertools import combinations, combinations_with_replacement
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

# P means nonempty (including the defect); F means the entire row is present.
# For any basis of three subset-sum masks over F_2, its integer matrix has
# odd determinant. Hence its three outputs can be prescribed arbitrarily
# within their respective rows, modulo every N=32*2^(k+1). If the four
# other rows are full, this certifies a cube, even with repeated generators
# or repeated defect rows. This rejection test is independent of k.
P = lambda r: 1 + r
F = lambda r: 33 + r
bases = [set(b) for b in combinations(range(1, 8), 3) if b[0] ^ b[1] ^ b[2]]
cuts = set()
low_triples = 0
for x, y, z in combinations_with_replacement(range(1, 32), 3):
    R = (0, x, y, (x+y)%32, z, (x+z)%32, (y+z)%32, (x+y+z)%32)
    if 0 in R[1:]:
        continue
    low_triples += 1
    for B in bases:
        full = {R[i] for i in range(1, 8) if i not in B}
        present = {R[i] for i in B} - full
        cuts.add(tuple(sorted([-F(r) for r in full] + [-P(r) for r in present])))
print("low triples, bases, distinct rejection clauses:", low_triples, len(bases), len(cuts), flush=True)

clauses = [[-P(0)]] + [[-F(r), P(r)] for r in range(32)]
top = 64
for parity, total in ((0, 20), (1, 21)):
    # Counting P[e] here gives 20 rather than 19 on even rows.
    lits = [v(r) for r in range(parity, 32, 2) for v in (P, F)]
    enc = CardEnc.equals(lits, total, top_id=top, encoding=EncType.totalizer)
    clauses.extend(enc.clauses)
    top = enc.nv

def count_cubes(A, N):
    mask = (1 << N) - 1
    def shift(bits, d):
        return ((bits >> d) | (bits << (N-d))) & mask
    total, witness = 0, None
    for x in range(N):
        if not (A >> x) & 1:
            continue
        H = A & shift(A, x)
        ys = H
        while ys:
            bit = ys & -ys
            ys -= bit
            y = bit.bit_length()-1
            zs = H & shift(H, y)
            total += zs.bit_count()
            if zs and witness is None:
                witness = (x, y, (zs & -zs).bit_length()-1)
    return total, witness

with Minisat22(bootstrap_with=clauses) as s:
    for c in sorted(cuts, key=lambda t: (len(t), t)):
        s.add_clause(c)
    # Odd units act on the universal low-row relaxation, so these four
    # valuations exhaust its possible nonzero even defect positions.
    for e in (2, 4, 8, 16):
        t = monotonic()
        s.conf_budget(30000)
        ans = s.solve_limited(assumptions=[P(e), -F(e)])
        print("relaxation e =", e, {True:"SAT", False:"UNSAT", None:"budget exhausted"}[ans],
              "seconds", round(monotonic()-t, 2), flush=True)
        if ans is not True:
            continue
        model = set(s.get_model())
        rows = [int(P(r) in model) + int(F(r) in model) for r in range(32)]
        rows[e] = 0
        assert sum(rows[::2]) == 19 and sum(rows[1::2]) == 21
        print("base row multiplicities:", "".join(map(str, rows)), flush=True)
        # One explicit nonconstant XOR section of these rows, evaluated
        # directly from the seven sums, both with and without the defect.
        for k in (1, 2, 3):
            N = 1 << (k+6)
            A = 1 << e
            for r, mult in enumerate(rows):
                for m in range(1 << k):
                    E = (m & 0x55).bit_count() & 1
                    O = (m & 0xaa).bit_count() & 1
                    h = (r.bit_count() & 1) ^ ((r & 1)*E) ^ (((r >> 1) & 1)*O)
                    for b in (0, 1):
                        if mult == 2 or (mult == 1 and b == h):
                            A |= 1 << (r + 32*m + (N//2)*b)
            assert A.bit_count() == 40*(1 << k)+1
            n, w = count_cubes(A, N)
            base, _ = count_cubes(A ^ (1 << e), N)
            print("k, size, ordered cubes, using defect, first witness:",
                  k, A.bit_count(), n, n-base, w, flush=True)
```
