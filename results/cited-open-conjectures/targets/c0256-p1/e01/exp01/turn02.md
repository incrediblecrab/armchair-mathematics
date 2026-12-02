```python
from bisect import bisect_right
from random import Random
from time import monotonic
from pysat.solvers import Minicard

N, K = 256, 161
F = (1 << N) - 1
rng = Random(256162)
start = monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def scan(A, sample=False):
    assert A.bit_count() == K and A & 3 == 2
    # In the doubled bit string, shifting right by t reads membership at i+t.
    AA = A | (A << N)
    C, rows, ends, repeated = 0, [], [], []
    for z in bits(A):
        D = A & (AA >> z)
        DD = D | (D << N)
        for u in bits(D):
            V = D & (DD >> u)
            if V:
                C += V.bit_count()
                if sample:
                    rows.append((z, u, V))
                    ends.append(C)
                    if z == u:
                        repeated.append((z, u, V))
    return C, rows, ends, repeated

def support(z, u, v):
    return tuple(sorted({z, u, v, (u+z)&255, (v+z)&255,
                         (u+v)&255, (z+u+v)&255}))

def draw(t):
    z, u, V = t
    j = rng.randrange(V.bit_count())
    while j:
        V &= V-1
        j -= 1
    return support(z, u, (V & -V).bit_length()-1)

def phases(A):
    return [i+1 if (A >> i) & 1 else -(i+1) for i in range(N)]

def random_mask():
    return 2 | sum(1 << r for r in rng.sample(range(2, N), K-1))

def verify(A):
    a = list(bits(A))
    s = set(a)
    return sum(1 for z in a for u in a if (z+u)&255 in s
               for v in a if (v+z)&255 in s and (v+u)&255 in s
               and (z+u+v)&255 in s)

def main():
    xs = list(range(1, N+1))
    seen, cuts = set(), set()
    best, bestA, best_origin = None, None, None
    sat_best = first = last = None
    proposals = rounds = budget_hits = 0
    status = "time limit"
    with Minicard() as S:
        S.add_clause([-1])
        S.add_clause([2])
        S.add_atmost(xs, K)
        S.add_atmost([-x for x in xs], N-K)
        S.set_phases(phases(random_mask()))
        # Start without warm cuts, so the very first answer is an unrestricted
        # model. Grow one persistent relaxation; never discard a learned cube cut.
        while monotonic()-start < 250:
            S.conf_budget(3000)
            ok = S.solve_limited()
            if ok is None:
                budget_hits += 1
                S.set_phases(phases(bestA if budget_hits % 3 == 1 and bestA
                                    else random_mask()))
                continue
            if not ok:
                status = "relaxation UNSAT (not independently certified)"
                break
            A = sum(1 << (x-1) for x in S.get_model() if 1 <= x <= N)
            assert A not in seen
            seen.add(A)
            rounds += 1
            C, rows, ends, rep = scan(A, True)
            first = C if first is None else first
            last = C
            sat_best = C if sat_best is None else min(C, sat_best)
            if best is None or C < best:
                best, bestA, best_origin = C, A, "SAT model"
            if C == 0:
                status = "counterexample"
                break

            edges = [draw(rows[bisect_right(ends, rng.randrange(C))])
                     for _ in range(100)]
            if rep:
                edges += [draw(rng.choice(rep)) for _ in range(12)]
            eligible = [r for r in bits(A) if r != 1]
            freq = dict.fromkeys(eligible, 0)
            for e in edges:
                for r in e:
                    if r != 1:
                        freq[r] += 1
            drop = max(eligible, key=lambda r: (freq[r], rng.random()))
            violated = sorted({e for e in edges if drop in e},
                              key=lambda e: (len(e), e))
            assert violated and all(e not in cuts for e in violated)
            for e in violated[:4]:
                assert all((A >> r) & 1 for r in e)
                S.add_clause([-(r+1) for r in e])
                cuts.add(e)

            # These swaps suggest phases only; none is imposed as an assumption.
            absent = list(bits((F ^ A) & ~1))
            options = []
            for add in rng.sample(absent, 5):
                B = A ^ (1 << drop) ^ (1 << add)
                score = scan(B)[0]
                proposals += 1
                options.append((score, B))
            score, B = min(options)
            if score < best:
                best, bestA, best_origin = score, B, "exactly scored swap"
            if score == 0:
                status = "counterexample"
                break
            S.set_phases(phases(random_mask() if rounds % 61 == 0 else B))
            if rounds <= 3 or rounds % 500 == 0:
                print("round", rounds, "C", C, "SAT best", sat_best,
                      "overall best", best, "cuts", len(cuts), flush=True)

        print("status:", status, "distinct unrestricted SAT models:", rounds,
              "swap evaluations:", proposals, "budget hits:", budget_hits,
              "persistent cube cuts:", len(cuts), flush=True)
        if bestA is not None:
            direct = verify(bestA)
            assert direct == best
            print("SAT C first/last/min:", first, last, sat_best,
                  "overall minimum:", best, "source:", best_origin,
                  "direct ordered count:", direct, "mask:", hex(bestA), flush=True)
            if direct == 0:
                print("COUNTEREXAMPLE:", list(bits(bestA)), flush=True)

main()
```
