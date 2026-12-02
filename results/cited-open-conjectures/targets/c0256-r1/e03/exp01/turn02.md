```python
from itertools import combinations
from math import comb, gcd
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def unsigned(x):
    return min(x % 128, -x % 128)

steps = tuple(k for k in range(1, 64) if k % 8)
units = tuple(range(1, 64, 2))

def ways(L, p):
    n = L - p + 1
    D = 2*n - p
    return sum(comb(n, h)*comb(h, D-h)
               for h in range((D+1)//2, min(D, n)+1))

def linear_masks(L, p):
    # Runs of ones separated by the L-p zeros, including both end runs.
    n = L-p+1
    D = 2*n-p
    for h in range((D+1)//2, min(D, n)+1):
        for short in combinations(range(n), h):
            for empty in combinations(short, D-h):
                runs = [2]*n
                for i in short:
                    runs[i] = 1
                for i in empty:
                    runs[i] = 0
                x = 0
                for r in runs:
                    x = (x << (r+1)) | ((1 << r)-1)
                yield x

def cyclic_masks(m, p):
    n = m-p
    D = 3*n-m
    # Translate one short omission gap to the origin.
    assert D > 0
    for h in range((D+1)//2, min(D, n)+1):
        for rest in combinations(range(1, n), h-1):
            short = (0,) + rest
            for tiny in combinations(short, D-h):
                gaps = [3]*n
                for i in short:
                    gaps[i] = 2
                for i in tiny:
                    gaps[i] = 1
                x = 0
                pos = 0
                for g in gaps:
                    x |= 1 << pos
                    pos += g
                yield ((1 << m)-1) ^ x

def template(m, L, p, masks):
    eligible = [k for k in range(2, m//2)
                if m//gcd(k, m) >= 32 and min(2*k, m-k) < L]
    full = (1 << m)-1
    options = set()
    for x in masks:
        assert x.bit_count() == p and x.bit_length() <= L
        flags = 0
        for k in eligible:
            r = (x >> k) | ((x << (m-k)) & full)
            r2 = (x >> (2*k)) | ((x << (m-2*k)) & full)
            if not (x & r & r2):
                flags |= 1 << k
        options.add(flags)
    # Columns are bitsets of possible window patterns allowing that step.
    opts = sorted(options)
    allopts = (1 << len(opts))-1
    columns = {}
    for k in eligible:
        bits = sum(1 << i for i, f in enumerate(opts) if (f >> k) & 1)
        if bits != allopts:
            columns[k] = bits
    return allopts, columns, len(opts)

def make_tests(o):
    tests = {u: [] for u in steps}
    stats = []
    for m in (32, 64, 128):
        if m < 128:
            lengths = [m]
        else:
            lengths = []
            for lo in range(10, 128, 10):
                feasible = [L for L in range(lo, min(lo+10, 128))
                            if 0 < ways(L, (L*o+127)//128) <= 40000]
                if feasible:
                    lengths.append(max(feasible))
        for L in lengths:
            p = (L*o+127)//128
            masks = cyclic_masks(m, p) if m == L else linear_masks(L, p)
            allopts, cols, count = template(m, L, p, masks)
            stats.append((m, L, p, count))
            for u in steps:
                if 128//gcd(128, u) == m:
                    tests[u].append((allopts, {unsigned(k*u): v for k, v in cols.items()}))
    print("o", o, "(cycle, window, required ones, distinct step patterns):", stats, flush=True)
    return tests

def possible(pairs, allopts):
    b = allopts
    for _, col in pairs:
        b &= col
        if not b:
            return False
    return bool(b)

def solve_case(o, minimum, base, tests):
    # At least the required number is equivalent to exactly that many marked
    # steps: unmarking a step never invalidates J. Keep a minimum-valuation
    # marked step and normalize it by an odd dilation.
    variables = [k for k in steps if k % base == 0]
    clauses = CardEnc.equals(variables, bound=minimum, top_id=64,
                             encoding=EncType.seqcounter).clauses + [[base]]
    with Solver(name='g4', bootstrap_with=clauses) as sat:
        seen = set()
        iterations = 0
        start = monotonic()
        while sat.solve():
            model = set(sat.get_model())
            S = tuple(k for k in variables if k in model)
            assert len(S) == minimum and base in S
            blockers = set()
            for u in S:
                for allopts, cols in tests[u]:
                    pairs = [(k, cols[k]) for k in S if k in cols]
                    if possible(pairs, allopts):
                        continue
                    i = 0
                    while i < len(pairs):
                        trial = pairs[:i] + pairs[i+1:]
                        if not possible(trial, allopts):
                            pairs = trial
                        else:
                            i += 1
                    bad = (u,) + tuple(k for k, _ in pairs)
                    for a in units:
                        blockers.add(tuple(sorted(unsigned(a*k) for k in bad)))
            if not blockers:
                print("WINDOW-FEASIBLE (not yet a J):", o, base, S,
                      "iterations", iterations, "cuts", len(seen), flush=True)
                return
            assert blockers - seen
            for cut in blockers - seen:
                sat.add_clause([-k for k in cut])
            seen.update(blockers)
            iterations += 1
            if monotonic()-start > 55:
                print("UNFINISHED", o, base, iterations, len(seen), flush=True)
                return
        print("UNSAT", o, "normalized base", base, "iterations", iterations,
              "distinct forbidden step sets", len(seen), flush=True)

# For each marked u, some translate of 0,u,...,(L-1)u has at least
# ceil(oL/128) selected positions, by averaging. Thin only this window
# to that weight. Every marked step must remain progression-free inside it.
for o, minimum in ((83, 8), (82, 9), (81, 9)):
    tests = make_tests(o)
    for base in (4, 2, 1):
        solve_case(o, minimum, base, tests)
```
