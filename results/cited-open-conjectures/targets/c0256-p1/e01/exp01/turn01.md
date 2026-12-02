```python
from collections import Counter
from itertools import combinations_with_replacement
from random import Random
from threading import Timer
from time import monotonic
from pysat.solvers import Minicard

N, K = 256, 161
FULL = (1 << N) - 1
rng = Random(256161)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def minus(m, u):
    return (m >> u) | ((m << (N - u)) & FULL)

def support(z, u, v):
    return tuple(sorted({z, u, v, (z+u) % N, (z+v) % N,
                         (u+v) % N, (z+u+v) % N}))

def separate(A):
    assert A.bit_count() == K and not A & 1 and A & 2
    C, candidates = 0, []
    for z in bits(A):
        D = A & minus(A, z)
        for u in bits(D):
            V = D & minus(D, u)
            C += V.bit_count()
            if z <= u:
                candidates.extend((z, u, v) for v in bits(V & (FULL << u)))
    assert C == sum(1 if z == v else 3 if z == u or u == v else 6
                    for z, u, v in candidates)
    return C, candidates

start = monotonic()
S = Minicard()
xs = list(range(1, N+1))
S.add_clause([-1])
S.add_clause([2])
S.add_atmost(xs, K)
S.add_atmost([-x for x in xs], N-K)
cuts = set()
best = None
best_A = None
nmodels = 0

def test(A, label):
    global best, best_A, nmodels
    C, witnesses = separate(A)
    nmodels += 1
    if best is None or C < best:
        best, best_A = C, A
    if not C:
        residues = list(bits(A))
        aset = set(residues)
        assert not any(aset.issuperset(support(*t))
                       for t in combinations_with_replacement(residues, 3))
        print("COUNTEREXAMPLE", residues, "ordered C =", C, flush=True)
        return False

    # Short supports propagate well; random witnesses also sample generic cubes.
    rng.shuffle(witnesses)
    sample = witnesses[:384]
    short = [t for t in witnesses if t[0] == t[1] or t[1] == t[2]]
    sample += short[:192]
    lifted = sample[:6] + short[:10]
    new = {support(*t) for t in sample}
    for t in lifted:
        e = support(*t)
        for a in range(1, N, 2):
            new.add(tuple(sorted((a*r) % N for r in e)))
    before = len(cuts)
    for e in sorted(new - cuts):
        S.add_clause([-(r+1) for r in e])
        cuts.add(e)
    assert len(cuts) > before or label.startswith("warm")
    if nmodels <= 20 or nmodels % 25 == 0 or C == best:
        print(label, "C", C, "witness", witnesses[0],
              "new_cuts", len(cuts)-before, "total_cuts", len(cuts), flush=True)
    return True

# These six warm starts represent every possible one-point extension of
# the paper's 160-set up to odd dilation. They impose no template on SAT.
base = sum(1 << r for r in range(N) if r % 2 or r % 8 == 4)
assert base.bit_count() == 160
status = "time limit"
for r in (2, 8, 16, 32, 64, 128):
    if not test(base | (1 << r), "warm+" + str(r)):
        status = "counterexample"
        break
else:
    timer = Timer(max(0.1, 260 - (monotonic()-start)), S.interrupt)
    timer.daemon = True
    timer.start()
    try:
        while monotonic()-start < 260:
            ans = S.solve_limited(expect_interrupt=True)
            if ans is None:
                break
            if not ans:
                status = "UNSAT on valid cuts; needs independently checked proof"
                break
            A = sum(1 << (x-1) for x in S.get_model() if 1 <= x <= N)
            if not test(A, "unrestricted#" + str(nmodels-5)):
                status = "counterexample"
                break
    finally:
        timer.cancel()
        timer.join()

print("status:", status, "tested:", nmodels, "unrestricted:", max(0, nmodels-6),
      "best ordered C:", best, "best mask (bit r = residue r):", hex(best_A),
      "cuts:", len(cuts), "solver stats:", S.accum_stats(), flush=True)
S.delete()
```
