```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="sperner10-"))
print("artifact directory:", work, flush=True)

src = r'''
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
from threading import Timer
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Glucose4

U = 1023
probes = [s for s in range(1024) if s.bit_count() == 5]
def interval(i, r):
    return sum(1 << ((i+j) % 10) for j in range(r))
def template(h):
    return frozenset(interval(i, 4 if i < h else 5) for i in range(9))
def comparable(a, b):
    return (a & b) in (a, b)
def rotate(a, k):
    return ((a << k) | (a >> (10-k))) & U

def check_reduction():
    # Weight numerator, with common denominator 210. Eight starts cannot suffice.
    assert 8 * max(comb(10, r) for r in range(11)) <= 2100
    census = Counter()
    for k in (9, 10):
        # Rotate the omitted start to 9 (zero-based) if k=9. Adjacent
        # lengths cannot decrease, or the later interval lies in the earlier.
        for rr in combinations_with_replacement(range(1, 10), k):
            if sum(comb(10, r) for r in rr) <= 2100:
                continue
            f = frozenset(interval(i, r) for i, r in enumerate(rr))
            if any(comparable(a,b) for a,b in combinations(f, 2)):
                continue
            orientations = [frozenset(rotate(a ^ c, j) for a in f)
                            for c in (0, U) for j in range(10)]
            hs = [h for h in range(4) if any(template(h) <= g for g in orientations)]
            assert hs
            census[k, tuple(hs)] += 10 if k == 9 else 1
    print("heavy interval antichains on one labeled cycle (starts, templates):",
          sorted(census.items()), flush=True)

def build(h):
    base = template(h)
    opt = [a for a in range(1024) if not any(comparable(a,b) for b in base)]
    n = len(opt)
    cnf = CNF()
    rows, cols = [], []
    for i, a in enumerate(opt):
        for j in range(i+1, n):
            if a & opt[j] == a:  # Proper submask has smaller integer value.
                rows.append(i)
                cols.append(j)
                cnf.append([-i-1, -j-1])
    poset = csr_matrix((np.ones(len(rows), dtype=np.int8), (rows, cols)), shape=(n,n))
    succ = maximum_bipartite_matching(poset, perm_type='column')
    heads = sorted(set(range(n)) - {int(x) for x in succ if x >= 0})
    chains = []
    for i in heads:
        ch = []
        while i != -1:
            ch.append(i)
            i = int(succ[i])
        chains.append(ch)
    assert sorted(i for ch in chains for i in ch) == list(range(n))
    w = len(base) + len(chains)
    print("h", h, "fixed", len(base), "optional by rank",
          sorted(Counter(a.bit_count() for a in opt).items()),
          "comparability conflicts", len(rows), "exact antichain width", w, flush=True)

    # Count empty chains, not individual members. Every nonempty chain
    # contains exactly one selected member because of the conflict clauses.
    top = n
    holes = []
    for ch in chains:
        top += 1
        holes.append(top)
        cnf.append([top] + [i+1 for i in ch])
        for i in ch:
            cnf.append([-top, -i-1])
    if w < 211:
        cnf.append([])
        return cnf, base, opt
    card = CardEnc.equals(lits=holes, bound=w-211, top_id=top, encoding=EncType.cardnetwrk)
    cnf.extend(card.clauses)
    top = max(top, card.nv)
    domain_sizes = Counter()
    profiles = []
    for s in probes:
        fixed_traces = {a & s for a in base}
        groups = {}
        for i,a in enumerate(opt):
            groups.setdefault(a & s, []).append(i)
        if len(fixed_traces | groups.keys()) < 32:
            domain_sizes[0] += 1  # Already has a missing trace in the entire pool.
            continue
        choices = []
        widths = []
        for t, members in sorted(groups.items()):
            if t in fixed_traces:
                continue
            if s in base or (s ^ U) in base:
                keep = np.ones(n, dtype=bool)
                keep[members] = False
                p = poset[keep][:, keep]
                child_width = len(base) + p.shape[0] - int(np.count_nonzero(
                    maximum_bipartite_matching(p, perm_type='column') >= 0))
                widths.append(child_width)
                if child_width < 211:
                    continue
            top += 1
            choices.append(top)
            for i in members:
                cnf.append([-top, -i-1])
        cnf.append(choices)
        domain_sizes[len(choices)] += 1
        if widths:
            profiles.append((max(widths), s, sorted(Counter(widths).items())))
    print("h", h, "missing-trace domain sizes", sorted(domain_sizes.items()),
          "best forced-probe split (worst width, probe mask, width histogram)",
          min(profiles, default=None), "CNF vars/clauses", cnf.nv, len(cnf.clauses), flush=True)
    return cnf, base, opt

def verify(h, f, out):
    f = sorted(f)
    assert len(set(f)) == len(f) == 211 and template(h) <= set(f)
    assert all(not comparable(a,b) for a,b in combinations(f,2))
    tables = {}
    for s in probes:
        pts = [1 << i for i in range(10) if s & (1 << i)]
        traces = {a & s for a in f}
        tables[s] = sum(1 << j for j in range(32)
                        if sum(p for k,p in enumerate(pts) if (j >> k) & 1) in traces)
    assert len(tables) == 252 and all(v.bit_count() < 32 for v in tables.values())
    vc = max(s.bit_count() for s in range(1024) if len({a & s for a in f}) == 1 << s.bit_count())
    assert vc <= 4
    (out / f"h{h}.witness").write_text(repr(f) + "\n" + repr(tables) + "\n")
    print("SAT h", h, "VCdim", vc, "members (bit 0 = point 1)", f,
          "all 252 trace tables (probe mask, realized-pattern bitmap)", sorted(tables.items()), flush=True)

def run(h, out, seconds):
    cnf, base, opt = build(h)
    with Glucose4(bootstrap_with=cnf.clauses, with_proof=True) as solver:
        solver.set_phases([i+1 if a.bit_count() == 5 else -i-1 for i,a in enumerate(opt)])
        timer = Timer(seconds, solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("h", h, {True:"SAT", False:"UNSAT", None:"OPEN (timeout)"}[ans],
              solver.accum_stats(), flush=True)
        if ans is True:
            pos = {v for v in solver.get_model() if v > 0}
            verify(h, base | {a for i,a in enumerate(opt) if i+1 in pos}, out)
        elif ans is False:
            cnf.to_file(str(out / f"h{h}.cnf"))
            proof = solver.get_proof()
            with (out / f"h{h}.drat").open("w") as fp:
                for line in proof:
                    print(line, file=fp)
                if not proof or proof[-1].strip() != "0":
                    print("0", file=fp)
            print("retained DIMACS and DRAT:", out / f"h{h}.cnf", out / f"h{h}.drat", flush=True)

if __name__ == "__main__":
    check_reduction()
    for h in (3, 2, 1, 0):
        run(h, Path(__file__).parent, 45)
'''
script = work / "experiment.py"
script.write_text(src)
exec(compile(src, str(script), "exec"), {"__name__": "__main__", "__file__": str(script)})
```
