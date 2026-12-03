```python
from itertools import combinations
from math import comb

# A is the common periodic core from the Kneser reduction (empty if d=4).
# A lies in a forced host Q union R, so exactly 4-e marks lie in A,
# where e=|D\A|. The other e+3 marks must be pairwise co-hosted.
cases = []
for e in range(1, 5):
    k = e + 3
    # Single partial run: each mark has at most 2(e-1) possible neighbors.
    # At equality every mark has its successor among the marks, and all
    # marks lie in one step-cycle. Thus that cycle has length k.
    if k - 1 <= 2*(e-1):
        assert k - 1 == 2*(e-1)
        cases.append(("run", e, k, set(range(e))))
    for m in range(2, e+1):
        full, partial = divmod(e, m)
        if not full or not partial:
            continue
        assert (full, partial) == (1, 1) and k > 2*m
        # The full coset and singleton coset differ by a fixed offset.
        # Occupied mark cosets form a clique in the offset cycle. More
        # than two are needed, so the component must be a triangle.
        cases.append(("full+singleton", e, 3*m, set(range(0, 3*m, 3)) | {1}))

print("shape e modulus placements max_eligible_outer_edges max_total_edges "
      "max_singletons_covered_by_one_outer_pair")
for shape, e, n, E in cases:
    hosts = [{(a+h) % n for a in E} for h in range(n)]
    k = e+3
    placements = 0
    best_edges = best_coverage = 0
    for marks in combinations(range(n), k):
        L = set(marks)
        placements += 1
        eligible = 0
        for p in combinations(marks, 2):
            allowed = [H for H in hosts if set(p) <= H]
            assert allowed  # Every singleton pair passes.
            covered = L.intersection(set.union(*allowed))
            best_coverage = max(best_coverage, len(covered))
            # For p to be a pattern edge it must co-occur with EVERY
            # singleton omission, including the ones outside p.
            eligible += (covered == L)
        best_edges = max(best_edges, eligible)
    cap = comb(7, 2) - comb(k, 2) + best_edges
    print(shape, e, n, placements, best_edges, cap, best_coverage)
    assert cap < 9
print("No residual placement supports nine pattern edges, for any d >= 4.")
```
