```python
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod
from pysat.solvers import Solver

M = 6
full = (1 << M) - 1
with Solver(name="g4") as sat:
    nv = 0

    def fresh():
        global nv
        nv += 1
        return nv

    def xor(a, b):
        c = fresh()
        for clause in ([a,b,-c], [-a,-b,-c], [a,-b,c], [-a,b,c]):
            sat.add_clause(clause)
        return c

    def odd(v):
        z = v[0]
        for a in v[1:]:
            z = xor(z, a)
        sat.add_clause([z])

    def lex_le(u, v):
        prefix = []
        for i, (a, b) in enumerate(zip(u, v)):
            sat.add_clause(prefix + [-a, b])
            if i + 1 < len(u):
                prefix.append(xor(a, b))

    A = [[fresh() for j in range(M)] for i in range(M)]
    for lines in (A, list(zip(*A))):
        for line in lines:
            odd(line)
        # A lexicographically least row-major representative under row and
        # column permutations has both its rows and columns in lex order.
        for u, v in zip(lines, lines[1:]):
            lex_le(u, v)

    cache = {1 << i: A[i] for i in range(M)}

    def output_bits(x):
        if x not in cache:
            b = x & -x
            cache[x] = [xor(a, c) for a, c in zip(output_bits(x ^ b), cache[b])]
        return cache[x]

    rounds, enforced = 0, set()
    while sat.solve():
        rounds += 1
        positive = {v for v in sat.get_model() if v > 0}
        rows = [sum((a in positive) << j for j, a in enumerate(row)) for row in A]
        outputs = [0] * (1 << M)
        for x in range(1, 1 << M):
            b = x & -x
            outputs[x] = outputs[x ^ b] ^ rows[b.bit_length() - 1]
        bad = [x for x in range(2, 1 << M, 2)
               if x.bit_count() + outputs[x].bit_count() == M]
        if not bad:
            print("SAT survivor, row masks:", rows, flush=True)
            break
        for x in bad:
            assert x not in enforced
            enforced.add(x)
            bits = output_bits(x)
            for y in range(1 << M):
                if y.bit_count() == M - x.bit_count():
                    sat.add_clause([-a if (y >> j) & 1 else a for j, a in enumerate(bits)])
    else:
        print("SAT result: UNSAT", "M:", M, "refinement rounds:", rounds,
              "half-vector constraints added:", len(enforced), flush=True)

# Independent census, without SAT or column symmetry breaking. Sort the
# rows; odd column parity then determines the last row from the first M-1.
odd_masks = [v for v in range(1 << M) if v.bit_count() % 2]
hist, example = Counter(), {}
for prefix in combinations_with_replacement(odd_masks, M - 1):
    last = full
    for v in prefix:
        last ^= v
    if last < prefix[-1]:
        continue
    rows = prefix + (last,)
    assert last.bit_count() % 2
    words = [0]
    for i, v in enumerate(prefix):
        words += [w ^ (1 << (M + i)) ^ v for w in words]
    # The omitted systematic bit is zero; complements give the other half.
    N = sum(w.bit_count() == M for w in words)
    hist[N] += factorial(M) // prod(factorial(c) for c in Counter(rows).values())
    example.setdefault(N, rows)

assert sum(hist.values()) == 1 << ((M - 1)**2)
print("indexed N_M : number of labeled matrices", sorted(hist.items()))
rows = example[min(hist)]
columns = [r & ((1 << (M - 1)) - 1) for r in rows] + [1 << j for j in range(M - 1)]
from itertools import combinations
from functools import reduce
from operator import xor as bitxor
direct = sum(reduce(bitxor, T, 0) == 0 for T in combinations(columns, M))
assert direct == min(hist)
print("minimum:", direct, "row masks:", rows, "punctured check columns:", columns)
```
