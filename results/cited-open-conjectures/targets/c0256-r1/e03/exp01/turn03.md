```python
from itertools import combinations
from math import comb, gcd
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def unsigned(k):
    return min(k % 128, (-k) % 128)

steps = tuple(k for k in range(1, 64) if k % 8)
units = range(1, 64, 2)

def ways(n, D):
    if D < 0:
        return 0
    return sum(comb(n, h) * comb(h, D-h)
               for h in range((D+1)//2, min(D, n)+1))

def deficits(n, D, rooted=False):
    for h in range((D+1)//2, min(D, n)+1):
        roots = ((0,)+tail for tail in combinations(range(1, n), h-1)) if rooted else combinations(range(n), h)
        for short in roots:
            for tiny in combinations(short, D-h):
                v = [0]*n
                for i in short:
                    v[i] = 1
                for i in tiny:
                    v[i] = 2
                yield v

def run_mask(v):
    mask = 0
    for d in v:
        r = 2-d
        mask = (mask << (1+r)) | ((1 << r)-1)
    return mask

def option_table(m, masks, L):
    ks = [k for k in range(2, m//2)
          if m//gcd(k, m) >= 32 and min(2*k, m-k) < L]
    ksflags = [(k, 2*k, 1 << k) for k in ks]
    full = (1 << m)-1
    options = set()
    for x in masks:
        xx = x | (x << m)
        flags = 0
        for k, kk, f in ksflags:
            if not (x & (xx >> k) & (xx >> kk)):
                flags |= f
        options.add(flags)
    opts = sorted(options)
    allopts = (1 << len(opts))-1
    cols = {k: sum(1 << i for i,v in enumerate(opts) if (v >> k) & 1)
            for k in ks}
    return allopts, {k:v for k,v in cols.items() if v != allopts}

def build(o):
    tests = {u:[] for u in steps}
    stats = []
    def add(m, masks, L, name):
        allopts, cols = option_table(m, masks, L)
        stats.append((name, L, allopts.bit_count()))
        for u in steps:
            if 128//gcd(128, u) == m:
                tests[u].append((allopts, {unsigned(u*k):v for k,v in cols.items()}))

    for m in (32, 64):
        p = (m*o+127)//128
        n = m-p
        add(m, (run_mask(v) for v in deficits(n, 3*n-m, True)), m, "cycle")

    # A dense linear window exists for each L, independently of its phase.
    # Choose lengths with cheap exhaustive enumeration, including lengths
    # immediately after a jump in the required weight.
    lengths = {}
    for L in range(10, 128):
        p = (L*o+127)//128
        n = L-p+1
        D = 2*n-p
        w = ways(n, D)
        if 0 < w <= 45000:
            lengths[(L//10, D)] = (L, n, D)
    for L,n,D in sorted(lengths.values()):
        add(128, (run_mask(v) for v in deficits(n, D)), L, "linear")

    # Also average over blocks of t consecutive omission gaps. Some block
    # has total deficit <= floor(t*(3*n-128)/n), where n is the omissions.
    n = 128-o
    blocks = {}
    for t in range(3, n):
        D = t*(3*n-128)//n
        if sum(ways(t, d) for d in range(D+1)) <= 45000:
            blocks[D] = t
    for D,t in sorted(blocks.items()):
        masks = (run_mask(v) for d in range(D+1) for v in deficits(t, d))
        add(128, masks, 3*t, "gaps")
    print("density", o, "templates (kind, maximum span, option count)", stats, flush=True)
    return tests

def possible(pairs, b):
    for _, col in pairs:
        b &= col
        if not b:
            return False
    return bool(b)

def solve(o, r, base, tests):
    vs = [k for k in steps if k % base == 0]
    if len(vs) < r:
        print("UNSAT by cardinality", o, base, "available", len(vs), "need", r, flush=True)
        return
    cnf = CardEnc.equals(vs, bound=r, top_id=64, encoding=EncType.seqcounter).clauses
    with Solver(name="g4", bootstrap_with=cnf+[[base]]) as sat:
        seen = set()
        rounds = 0
        start = monotonic()
        while sat.solve():
            model = set(sat.get_model())
            S = tuple(k for k in vs if k in model)
            assert len(S) == r and base in S
            cuts = set()
            for u in S:
                for opts, cols in tests[u]:
                    pairs = [(k, cols[k]) for k in S if k in cols]
                    if possible(pairs, opts):
                        continue
                    i = 0
                    while i < len(pairs):
                        rest = pairs[:i]+pairs[i+1:]
                        if possible(rest, opts):
                            i += 1
                        else:
                            pairs = rest
                    bad = (u,)+tuple(k for k,_ in pairs)
                    for a in units:
                        cuts.add(tuple(sorted(unsigned(a*k) for k in bad)))
            if not cuts:
                print("SURVIVES WINDOWS, not yet a mask", o, base, S, rounds, len(seen), flush=True)
                return
            assert cuts-seen
            for cut in cuts-seen:
                sat.add_clause([-k for k in cut])
            seen.update(cuts)
            rounds += 1
            if monotonic()-start > 65:
                print("INCOMPLETE", o, base, rounds, len(seen), flush=True)
                return
        print("UNSAT", o, "base", base, "rounds", rounds, "cuts", len(seen), flush=True)

for o in (82, 81):
    tests = build(o)
    for base in (4, 2, 1):
        solve(o, 9, base, tests)

A = {a for a in range(256) if a % 8 in (1, 3, 4, 5, 7)}
count = sum(((x+z) % 256 in A and (y+z) % 256 in A and (x+y+z) % 256 in A)
            for x in A for y in A if (x+y) % 256 in A for z in A)
print("lower-bound construction mod 256: size, ordered triples:", len(A), count)
```
