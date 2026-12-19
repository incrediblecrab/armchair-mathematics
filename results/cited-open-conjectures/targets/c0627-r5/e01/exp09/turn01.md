```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from pysat.solvers import Solver

# At q=4 first test the three-zero construction without spending either
# closing term or any padding. A 20-term witness in this core also works
# for triangle padding, and scales by q/4 at every larger dyadic q.
wt = int.bit_count
V = range(32)
FULL = (1 << 32) - 1

def images(cols):
    im = [0] * 32
    for b in range(1, 32):
        bit = b & -b
        im[b] = im[b ^ bit] ^ cols[bit.bit_length() - 1]
    return im

def core_test(R, im):
    # M = R + 2Z; here R is described by five packed binary columns.
    # Split each multiplicity 0..3 into one low bit and one doubled bit.
    # H[h] contains the syndromes attainable using exactly h doubled bits.
    if im[31] == 31:
        return "all doubled", None
    H = [0] * 11
    for b in V:
        for a in V:
            H[wt(a) + wt(b)] |= 1 << (a ^ im[b])
    constraints = []
    for b in range(1, 32):
        a = im[b]  # Necessary and sufficient for an even low-bit sum.
        w = wt(a) + wt(b)
        if w % 2:
            continue
        reachable = H[10 - w // 2]
        if reachable == FULL:
            return "full syndrome layer", None
        carry = 0
        for i in range(5):
            n = ((a >> i) & 1) + sum((R[j] >> i) & 1
                                      for j in range(5) if b >> j & 1)
            assert not n % 2
            carry |= ((n // 2) % 2) << i
        constraints.append((b, carry, reachable))

    # Boolean variable (b,i) represents coordinate i of Z*b. Enforce
    # linearity, then forbid precisely the assignments giving any witness.
    var = lambda b, i: 5 * (b - 1) + i + 1
    with Solver(name="g3") as s:
        for b in range(1, 32):
            d = b & -b
            if b == d:
                continue
            for i in range(5):
                x, y, z = var(d, i), var(b ^ d, i), var(b, i)
                for clause in ([-x,-y,-z], [x,y,-z], [-x,y,z], [x,-y,z]):
                    s.add_clause(clause)
        for b, carry, reachable in constraints:
            for v in V:
                if reachable >> (v ^ carry) & 1:
                    s.add_clause([-var(b,i) if v >> i & 1 else var(b,i)
                                  for i in range(5)])
        if not s.solve():
            return "incompatible lift constraints", None
        pos = set(x for x in s.get_model() if x > 0)
        M = tuple(tuple(((R[j] >> i) & 1) + 2*(var(1 << j,i) in pos)
                        for i in range(5)) for j in range(5))
        return "exceptional core", M

def exact_counts(M):
    from itertools import product
    close = [(1,)*5, tuple(sum(col[i] for col in M) % 4 for i in range(5))]
    core20 = padded15 = 0
    for t in product(range(4), repeat=5):
        y = [sum(t[j]*M[j][i] for j in range(5)) for i in range(5)]
        ways = 1
        for v in t:
            ways *= comb(3,v)
        for mask in range(4):
            x = [(-y[i] - sum(close[j][i] for j in range(2) if mask >> j & 1)) % 4
                 for i in range(5)]
            size = sum(t) + sum(x) + wt(mask)
            mult = ways
            for v in x:
                mult *= comb(3,v)
            if mask == 0 and size == 20:
                core20 += mult
            if 0 <= 15-size <= 3:
                padded15 += mult * comb(3,15-size)
    return core20, padded15

# Quotient the ordered invertible binary matrices by permutations of the
# standard coordinates and by permutations of the five second-block columns.
actions = []
for p in permutations(range(5)):
    actions.append([1 << sum(((v >> i) & 1) << p[i] for i in range(5))
                    for v in V])
seen = set()
reps, ordered = Counter(), Counter()
exception_examples = []
for R in combinations(range(1,32), 5):
    key = sum(1 << v for v in R)
    if key in seen:
        continue
    im = images(R)
    if len(set(im)) != 32:
        continue
    orbit = {sum(act[v] for v in R) for act in actions}
    seen.update(orbit)
    outcome, M = core_test(R, im)
    reps[outcome] += 1
    ordered[outcome] += len(orbit)*120
    if M is not None and len(exception_examples) < 6:
        n, p = exact_counts(M)
        assert n == 0
        exception_examples.append((M,n,p))
assert sum(ordered.values()) == 31*30*28*24*16
print("q=4 unsplit, classification of binary reductions (not counts of lifts)")
print("orbit representatives:", dict(reps))
print("ordered reductions:", dict(ordered))
print("lifts per ordered reduction:", 2**25)
print("exception samples (columns mod 4, indexed core N20, three-zero padded N15):",
      exception_examples)
```
