```python
from fractions import Fraction
import networkx as nx
import numpy as np

B = 10000  # All printed interval endpoints are integers in units of 1/B.

def complete(s):
    return nx.Graph((max(0, (v - 2) // 2), v) for v in range(1, s))

def saturate(core):
    tree = core.copy()
    for v, deg in core.degree():
        for _ in range(3 - deg):
            tree.add_edge(v, len(tree))
    return tree

def enclosure(seed, t):
    dist = dict(nx.all_pairs_shortest_path_length(seed))
    cells = [(v, 0) for v in seed]
    cells += [(v, a) for v, deg in seed.degree() if deg == 1
              for a in range(1, t + 1)]
    assert sum(1 << a for _, a in cells) == (len(seed) + 2) * (1 << t) - 2

    def entry(v, a, w, b):
        total = (dist[v][w] + a + b) << b
        if v == w:
            # At prefix length k, exactly 2^(b-k) target paths still
            # share the source path; each shared edge saves two steps.
            total -= 2 * sum(1 << (b-k) for k in range(1, min(a, b)+1))
        return total

    Q = np.array([[entry(v, a, w, b) for w, b in cells]
                  for v, a in cells], dtype=object)
    x = np.ones(len(cells), dtype=object)
    for k in range(101):
        y = Q @ x
        if k >= 32:
            # Strict outward rounding of the exact Collatz-Wielandt bounds.
            lo = min((B*yi - 1) // xi for xi, yi in zip(x, y))
            hi = max((B*yi) // xi + 1 for xi, yi in zip(x, y))
            if hi - lo <= 2:
                return lo, hi, k
        x = y
    raise ArithmeticError("Perron enclosure did not narrow sufficiently")

total = wins = losses = unresolved = max_k = increases = decreases = steps = 0
for s in range(12, 21, 2):
    C = complete(s)
    diam = nx.diameter(C)
    ref = [enclosure(C, t) for t in range(7)]
    max_k = max(max_k, *(r[2] for r in ref))
    cores, runs = [], []
    for core in nx.nonisomorphic_trees((s-2)//2):
        if max(dict(core.degree()).values()) > 3:
            continue
        tree = saturate(core)
        assert len(tree) == s and set(dict(tree.degree()).values()) == {1, 3}
        if nx.diameter(tree) != diam + 1:
            continue
        edges = sorted(tuple(sorted(e)) for e in core.edges())
        cores.append(edges)
        run = [enclosure(tree, t) for t in range(7)]
        runs.append(run)
        max_k = max(max_k, *(r[2] for r in run))
        outcomes, abs_gaps, rel_gaps = [], [], []
        for (lo, hi, _), (cl, ch, _) in zip(run, ref):
            outcome = "win" if hi <= cl else "loss" if ch <= lo else "unresolved"
            outcomes.append(outcome)
            total += 1
            wins += outcome == "win"
            losses += outcome == "loss"
            unresolved += outcome == "unresolved"
            abs_gaps.append((lo-ch, hi-cl))
            rel_gaps.append((Fraction(lo-ch, ch), Fraction(hi-cl, cl)))
        for t in range(1, 7):
            steps += 1
            increases += abs_gaps[t][0] >= abs_gaps[t-1][1]
            decreases += rel_gaps[t][1] <= rel_gaps[t-1][0]
        if "win" in outcomes or "unresolved" in outcomes:
            print("CANDIDATE", s, edges, outcomes, "T intervals", run, "C intervals", ref)

    print("s =", s, "diam(C_s) =", diam, "retained seeds =", len(runs))
    print("t  n  C_interval  min_competitor_interval  possible_minimizer_ids")
    used = set()
    for t, (cl, ch, _) in enumerate(ref):
        if not runs:
            continue
        lo = min(run[t][0] for run in runs)
        hi = min(run[t][1] for run in runs)
        ids = [i for i, run in enumerate(runs) if run[t][0] < hi]
        used.update(ids)
        print(t, (s+2)*(1 << t)-2, (cl, ch), (lo, hi), ids)
    print("minimizer core edges:", {i: cores[i] for i in sorted(used)})

print("scale", B, "comparisons", total, "wins", wins, "losses", losses,
      "unresolved", unresolved, "maximum power k in x=Q^k*1", max_k)
print("growth transitions", steps, "certified absolute gap increases", increases,
      "certified relative gap decreases", decreases)
```
