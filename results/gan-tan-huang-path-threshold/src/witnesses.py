"""Exact checks of the counterexample families to Conjecture 1.7 (arXiv:2611.22824v1).

B(n,d,k) = m(n-1)/d + (1 - m/d)(n-1)m/(m + d(d-1)) + 2,  m = floor((k-3)/4), exact Fractions.
For each graph: degrees, theta_plus, connectivity and the exact longest path are computed from the adjacency lists.
Longest path: DFS with twin reduction (two unvisited twins are exchanged by an automorphism fixing everything else, so only the smallest is tried).
"""
from fractions import Fraction as F
import sys, time

sys.setrecursionlimit(10000)


def m_of(k):
    return (k - 3) // 4  # Python floor division = floor, also for negatives


def B(n, d, k):
    m = m_of(k)
    return F(m * (n - 1), d) + (1 - F(m, d)) * F((n - 1) * m, m + d * (d - 1)) + 2


def Bsimple(n, d, k):
    m = m_of(k)
    return 2 + F(m * d * (n - 1), d * d - d + m)


class G:
    def __init__(self, n):
        self.n = n
        self.adj = [set() for _ in range(n)]

    def add(self, u, v):
        assert u != v
        self.adj[u].add(v)
        self.adj[v].add(u)

    def deg(self, v):
        return len(self.adj[v])

    def theta(self, d):
        return sum(1 for v in range(self.n) if self.deg(v) >= d)

    def connected(self):
        seen = {0}
        st = [0]
        while st:
            u = st.pop()
            for w in self.adj[u]:
                if w not in seen:
                    seen.add(w)
                    st.append(w)
        return len(seen) == self.n

    def twin_classes(self):
        key = {}
        cls = [0] * self.n
        for v in range(self.n):
            kf = ("f", frozenset(self.adj[v]))
            kt = ("t", frozenset(self.adj[v] | {v}))
            # false twins share N(v); true twins share N[v]; use whichever key already exists
            if kf in key:
                cls[v] = key[kf]
            elif kt in key:
                cls[v] = key[kt]
            else:
                key[kf] = v
                key[kt] = v
                cls[v] = v
        return cls

    def longest_path(self, cap=None):
        """Exact number of vertices on a longest path (stops early once cap vertices are reached)."""
        cls = self.twin_classes()
        best = [0]
        visited = [False] * self.n

        def pick(cands):
            seen_cls = set()
            out = []
            for w in sorted(cands):
                if visited[w]:
                    continue
                c = cls[w]
                if c in seen_cls:
                    continue
                seen_cls.add(c)
                out.append(w)
            return out

        def dfs(u, length):
            if length > best[0]:
                best[0] = length
            if cap is not None and best[0] >= cap:
                return True
            for w in pick(self.adj[u]):
                visited[w] = True
                if dfs(w, length + 1):
                    return True
                visited[w] = False
            return False

        for s in pick(range(self.n)):
            visited[s] = True
            if dfs(s, 1):
                return best[0]
            visited[s] = False
        return best[0]


def complete_bipartite(a, b):
    g = G(a + b)
    for i in range(a):
        for j in range(a, a + b):
            g.add(i, j)
    return g


def double_star(d):
    # centres 0,1; d-1 leaves each
    g = G(2 * d)
    g.add(0, 1)
    x = 2
    for c in (0, 1):
        for _ in range(d - 1):
            g.add(c, x)
            x += 1
    return g


def hub_of_stars(t, d):
    # hub 0 adjacent to centres c_1..c_t; each centre has d-1 leaves; hub gets max(0, d-t) extra leaves
    n = 1 + t * d + max(0, d - t)
    g = G(n)
    x = 1
    for _ in range(t):
        c = x
        x += 1
        g.add(0, c)
        for _ in range(d - 1):
            g.add(c, x)
            x += 1
    while x < n:
        g.add(0, x)
        x += 1
    return g


def k2t_pendants(t, d):
    # A = {0,1}; V = {2..t+1}, each adjacent to 0 and 1; each v in V has d-2 pendant leaves
    n = 2 + t * (d - 1)
    g = G(n)
    x = 2 + t
    for i in range(t):
        v = 2 + i
        g.add(0, v)
        g.add(1, v)
        for _ in range(d - 2):
            g.add(v, x)
            x += 1
    assert x == n
    return g


def k3_join_pendant(d):
    # triangle {0,1,2} joined to independent set I = {3..d}, |I| = d-2; vertex 3 gets d-3 pendant leaves
    n = 2 * d - 2
    g = G(n)
    g.add(0, 1); g.add(1, 2); g.add(0, 2)
    for v in range(3, d + 1):
        for a in range(3):
            g.add(a, v)
    x = d + 1
    for _ in range(d - 3):
        g.add(3, x)
        x += 1
    assert x == n
    return g


def check(name, g, n, d, k, results):
    assert g.n == n
    assert k <= d < n and k >= 1
    th = g.theta(d)
    con = g.connected()
    lp = g.longest_path()
    b = B(n, d, k)
    ok = con and lp <= k and th >= b
    results.append((name, n, d, k, th, b, lp, con, ok))
    return ok


def main():
    t0 = time.time()
    # 1. The simplification B = 2 + m d (n-1)/(d^2 - d + m) and nonzero denominator, over a grid including k = 1, 2
    cnt = 0
    for k in range(1, 41):
        for d in range(k, 46):
            m = m_of(k)
            assert m + d * (d - 1) != 0, (k, d)
            for n in range(d + 1, d + 60):
                assert B(n, d, k) == Bsimple(n, d, k), (n, d, k)
                cnt += 1
    print(f"identity B = 2 + m d (n-1)/(d^2-d+m): checked on {cnt} triples (1<=k<=40, k<=d<=45, d<n<d+60), denominator never 0")

    res = []
    # 2. K_{a,d}, a = floor((k-1)/2), n = a + d, all k <= 40 with k <= d <= k+8; graphs built and longest path computed
    fam = {}
    for k in range(4, 41):
        a = (k - 1) // 2
        for d in range(k, k + 9):
            g = complete_bipartite(a, d)
            ok = check(f"K_{{{a},{d}}}", g, a + d, d, k, res)
            fam.setdefault(k, []).append(ok)
    print("K_{a,d} family, a=floor((k-1)/2), n=a+d, d in [k,k+8]:")
    for k in sorted(fam):
        print(f"  k={k}: works for {sum(fam[k])}/{len(fam[k])} values of d")
    # arithmetic only (theta = a, longest path 2a+1 by the lemma) for k up to 400 and d up to k+200
    bad = []
    for k in range(9, 401):
        a = (k - 1) // 2
        for d in range(k, k + 201):
            n = a + d
            if not (a > B(n, d, k)):
                bad.append((k, d))
    print(f"  arithmetic, strict a > B, 9<=k<=400, k<=d<=k+200: failures = {bad[:10]} (count {len(bad)})")
    # complete bipartite for k = 7, 8: no K_{3,b} works for any d (theta <= 3 < B)
    worst = []
    for k in (7, 8):
        for d in range(k, 60):
            for b in range(1, 200):
                n = 3 + b
                if not (d < n):
                    continue
                th = (3 if b >= d else 0) + (b if 3 >= d else 0)
                if th >= B(n, d, k):
                    worst.append((k, d, b))
    print(f"  K_{{3,b}} for k=7,8 (d<=59, b<=199): cases with theta >= B: {worst}")

    # 3. k = 7, 8: K_{2,t} with d-2 pendant leaves on each of the t vertices; t = d (equality) and t = d+1 (strict)
    for k in (7, 8):
        for d in range(k, k + 8):
            for t in (d - 1, d, d + 1):
                g = k2t_pendants(t, d)
                check(f"K2t+pend t={t}", g, 2 + t * (d - 1), d, k, res)
    # 4. k = 8: triangle joined to d-2 independent vertices, one of them with d-3 pendant leaves; n = 2d-2
    for d in range(8, 20):
        check("K3vI+pend", k3_join_pendant(d), 2 * d - 2, d, 8, res)
    # 5. k = 4, 5, 6: double star, n = 2d (theta = B = 2)
    for k in (4, 5, 6):
        for d in range(k, k + 10):
            check("double star", double_star(d), 2 * d, d, k, res)
    # 6. k = 5, 6: hub of stars (strict, unbounded)
    for k in (5, 6):
        for d in range(k, k + 4):
            for t in (2, 3, d, 2 * d):
                g = hub_of_stars(t, d)
                check(f"hub-of-stars t={t}", g, g.n, d, k, res)
    # 7. k = 3, 4 sanity: double star contains P_4 so it does not refute k=3
    for d in range(3, 8):
        check("double star (k=3)", double_star(d), 2 * d, d, 3, res)

    print()
    print("name | n | d | k | theta+ | B | B (decimal) | longest path (vertices) | connected | counterexample")
    for (name, n, d, k, th, b, lp, con, ok) in res:
        if name.startswith("K_{") and not (d in (k, k + 1) or k <= 10):
            continue
        print(f"{name} | {n} | {d} | {k} | {th} | {b} | {float(b):.4f} | {lp} | {con} | {ok}")
    print(f"\nall K_{{a,d}} rows with k>=9 are counterexamples: {all(r[8] for r in res if r[0].startswith('K_{') and r[3] >= 9)}")
    print(f"K_{{a,d}} rows with k<=8 that are counterexamples: {[r[:4] for r in res if r[0].startswith('K_{') and r[3] <= 8 and r[8]]}")
    print(f"elapsed {time.time() - t0:.1f} s")


main()
