#!/usr/bin/env python3
"""Gate for results/gan-tan-huang-path-threshold (Z. Gan, Z. Tan, Y. Huang, arXiv:2611.22824v1, Conjecture 1.7).

Conjecture 1.7: for positive integers k <= d < n and a connected n-vertex graph G, if
  theta_+ >= m (n-1)/d + (1 - m/d) (n-1) m / (m + d(d-1)) + 2,   m = floor((k-3)/4),
where theta_+ is the number of vertices of degree at least d, then G contains a path P_{k+1} (a path on k+1 vertices).

Witness: K_{4,9} with n = 13, d = k = 9, and the family K_{r,k+1}, r = floor((k-1)/2), d = k+1, for k = 9..29.
Standard library only, exact arithmetic. The threshold is computed twice (Fractions; cleared denominators in integers);
the longest path is found by exhaustive search for K_{4,9} and K_{4,10} and bounded for every member by the bipartite
alternation argument. Then planted defects. Exit 0 only if every check passes.
"""
import sys
from pathlib import Path
from fractions import Fraction

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


def threshold_fraction(n, d, k):
    m = (k - 3) // 4
    return Fraction(m * (n - 1), d) + (1 - Fraction(m, d)) * Fraction((n - 1) * m, m + d * (d - 1)) + 2


def meets_threshold_integer(theta, n, d, k):
    """theta >= threshold, multiplied through by the positive integer d (m + d(d-1))."""
    m = (k - 3) // 4
    D = m + d * (d - 1)
    return theta * d * D >= m * (n - 1) * D + (d - m) * (n - 1) * m + 2 * d * D


def complete_bipartite(r, s):
    left, right = list(range(r)), list(range(r, r + s))
    adj = {v: set() for v in range(r + s)}
    for a in left:
        for b in right:
            adj[a].add(b)
            adj[b].add(a)
    return adj, left, right


def connected(adj):
    start = next(iter(adj))
    seen, stack = {start}, [start]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(adj)


def longest_path_vertices(adj, stop_at=None):
    """Exhaustive depth-first search over all simple paths; returns the largest number of vertices on a path."""
    best = 0

    def dfs(v, visited, length):
        nonlocal best
        if length > best:
            best = length
        if stop_at is not None and best >= stop_at:
            return True
        for w in adj[v]:
            if w not in visited:
                visited.add(w)
                if dfs(w, visited, length + 1):
                    return True
                visited.remove(w)
        return False

    for v in adj:
        if dfs(v, {v}, 1):
            break
    return best


def alternation_bound(adj, left, right):
    """In a bipartite graph every path alternates sides, so it has at most 2 min(|L|,|R|) + 1 vertices."""
    L, R = set(left), set(right)
    proper = all((a in L) != (b in L) for a in adj for b in adj[a]) and L.isdisjoint(R) and len(L) + len(R) == len(adj)
    return proper, 2 * min(len(L), len(R)) + 1


def explicit_path(left, right):
    """right[0], left[0], right[1], left[1], ..., left[-1], right[len(left)]: 2|left| + 1 vertices."""
    p = []
    for i, a in enumerate(left):
        p += [right[i], a]
    return p + [right[len(left)]]


def is_path(adj, p):
    return len(set(p)) == len(p) and all(p[i + 1] in adj[p[i]] for i in range(len(p) - 1))


def main():
    # ---- the stated witness K_{4,9}, n = 13, d = k = 9
    n, d, k = 13, 9, 9
    adj, left, right = complete_bipartite(4, 9)
    theta = sum(1 for v in adj if len(adj[v]) >= d)
    T = threshold_fraction(n, d, k)
    check("K_{4,9}: n = 13 vertices, connected, and k <= d < n (9 <= 9 < 13)", len(adj) == n and connected(adj) and k <= d < n)
    check("K_{4,9}: theta_+ = 4 (the four vertices of degree 9; the other nine have degree 4)", theta == 4)
    check("K_{4,9}: threshold = 254/73 (about 3.479)", T == Fraction(254, 73))
    check("K_{4,9}: theta_+ = 4 >= 254/73 (Fractions) and the cleared-denominator integer test agrees",
          theta >= T and meets_threshold_integer(theta, n, d, k))
    q16 = ((k - 3) // 4) * ((n - 1) // d) + 2
    check("K_{4,9} also meets the earlier Question 1.6 threshold floor((k-3)/4) floor((n-1)/d) + 2 = 3", q16 == 3 and theta >= q16)
    lp = longest_path_vertices(adj)
    check("K_{4,9}: exhaustive search, longest path has 9 vertices, so no P_10", lp == 9)
    proper, bound = alternation_bound(adj, left, right)
    check("K_{4,9}: bipartite alternation bound gives at most 9 vertices, and an explicit 9-vertex path exists",
          proper and bound == 9 and is_path(adj, explicit_path(left, right)) and len(explicit_path(left, right)) == 9)

    # ---- the family K_{r,k+1}, r = floor((k-1)/2), d = k+1, k = 9..29
    fam_ok = True
    for k in range(9, 30):
        r = (k - 1) // 2
        d, n = k + 1, r + k + 1
        adj, left, right = complete_bipartite(r, k + 1)
        theta = sum(1 for v in adj if len(adj[v]) >= d)
        T = threshold_fraction(n, d, k)
        proper, bound = alternation_bound(adj, left, right)
        row = (k <= d < n and connected(adj) and theta == r and theta >= T and meets_threshold_integer(theta, n, d, k)
               and proper and bound == 2 * r + 1 and bound < k + 1 and is_path(adj, explicit_path(left, right)))
        print("      k=%2d: K_{%d,%d}, n=%d, d=%d, theta_+=%d, threshold=%s (%.3f), longest path %d < %d" % (
            k, r, k + 1, n, d, theta, T, float(T), bound, k + 1))
        fam_ok = fam_ok and row
    check("family K_{floor((k-1)/2),k+1} with d = k+1 meets the hypothesis and has no P_{k+1} for every k = 9..29", fam_ok)
    adj, left, right = complete_bipartite(4, 10)
    check("K_{4,10} (k = 9, d = 10): exhaustive search agrees, longest path has 9 vertices", longest_path_vertices(adj) == 9)

    # ---- the degenerate range k = 5, 6, where floor((k-3)/4) = 0 and the threshold is 2
    adj, left, right = complete_bipartite(2, 5)
    theta = sum(1 for v in adj if len(adj[v]) >= 5)
    check("degenerate case: K_{2,5} (n = 7, d = k = 5) has theta_+ = 2 >= threshold 2 and longest path 5 < 6 vertices",
          threshold_fraction(7, 5, 5) == 2 and theta == 2 and meets_threshold_integer(2, 7, 5, 5) and longest_path_vertices(adj) == 5)
    short = []
    for k in (7, 8):
        r = (k - 1) // 2
        for s in (k, k + 1):
            n, d = r + s, s
            short.append(r < threshold_fraction(n, d, k))
    check("for k = 7, 8 the members K_{floor((k-1)/2),k} and K_{floor((k-1)/2),k+1} (d = larger side) stay below the threshold", all(short))

    # ---- planted defects
    adj, left, right = complete_bipartite(4, 9)
    adj[right[0]].add(right[1])
    adj[right[1]].add(right[0])
    check("plant: one extra edge inside the large side of K_{4,9} creates a P_10, and the exhaustive search finds it",
          longest_path_vertices(adj, stop_at=10) >= 10)
    check("plant: the alternation bound refuses to apply once the graph is not bipartite on those sides", not alternation_bound(adj, left, right)[0])
    check("plant: theta_+ = 3 is below the threshold 254/73 in both tests",
          not (3 >= threshold_fraction(13, 9, 9)) and not meets_threshold_integer(3, 13, 9, 9))
    agree = all((t >= threshold_fraction(n, d, k)) == meets_threshold_integer(t, n, d, k)
                for k in range(3, 40) for d in range(max(k, 2), 40) for n in range(d + 1, d + 30, 7) for t in range(0, 30))
    check("plant: the two threshold computations agree on a grid of (n, d, k, theta) values", agree)

    # ---- the k = 4..8 witnesses and the k <= 3 double stars, by src/witnesses.py (exact fractions, exhaustive longest path)
    import subprocess
    w = subprocess.run([sys.executable, str(Path(__file__).resolve().parent / "witnesses.py")], capture_output=True, text=True)
    check("src/witnesses.py exits 0 and confirms every K_{a,d} row with k >= 9 is a counterexample",
          w.returncode == 0 and "all K_{a,d} rows with k>=9 are counterexamples: True" in w.stdout)

    print("%d of %d checks passed" % (sum(OK), len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
