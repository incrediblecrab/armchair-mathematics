#!/usr/bin/env python3
"""Gate for results/normal-complexes-hirsch-fd1 (B. Benedetti, G. Menara, arXiv:2611.08071v1, Question 9.3).

Question 9.3: do normal complexes with fd(Delta) = 1 satisfy the Hirsch bound diam(Delta) <= n - d?
Definitions (pages 1, 2, 3, 7): Delta is a pure (d-1)-dimensional simplicial complex on n vertices; its dual graph has
the facets as nodes, adjacent when they share exactly d-1 vertices; diam is the diameter of the dual graph. Delta is
normal if for every face sigma, including the empty one, the facets containing sigma induce a connected subgraph of
the dual graph. A complex is flag if every minimal nonface has two elements. lk(sigma) = {tau : tau cap sigma = empty,
tau cup sigma in Delta}. fd(Delta) = 1 + max{|sigma| : sigma in Delta, lk(sigma) not flag}, with max of the empty set = -1.

Witness: the pure 2-dimensional complex (d = 3) on n = 7 vertices with facets 012 123 034 025 145 345 036 136 056 156:
normal, fd = 1, diam = 5 > 4 = n - d.
Standard library only. Diameter twice (BFS; Floyd-Warshall), normality twice (BFS per face; union-find per face),
flagness twice (minimal nonfaces; clique complex of the 1-skeleton). Then planted defects. Exit 0 only if all pass.
"""
import sys
from itertools import combinations
from collections import deque

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


FACETS = [(0, 1, 2), (1, 2, 3), (0, 3, 4), (0, 2, 5), (1, 4, 5), (3, 4, 5), (0, 3, 6), (1, 3, 6), (0, 5, 6), (1, 5, 6)]


def faces_of(facets):
    out = set()
    for f in facets:
        for r in range(len(f) + 1):
            out.update(frozenset(c) for c in combinations(f, r))
    return out


def dual_adjacency(facets, d):
    F = [frozenset(f) for f in facets]
    return {i: [j for j in range(len(F)) if j != i and len(F[i] & F[j]) == d - 1] for i in range(len(F))}


def bfs_dist(adj, s, allowed=None):
    dist, q = {s: 0}, deque([s])
    while q:
        v = q.popleft()
        for w in adj[v]:
            if w not in dist and (allowed is None or w in allowed):
                dist[w] = dist[v] + 1
                q.append(w)
    return dist


def diameter_bfs(adj):
    best, pair = 0, None
    for s in adj:
        dist = bfs_dist(adj, s)
        if len(dist) < len(adj):
            return None, None
        for t, x in dist.items():
            if x > best:
                best, pair = x, (s, t)
    return best, pair


def diameter_floyd(facets, d):
    m = len(facets)
    INF = 10 ** 9
    D = [[0 if i == j else (1 if len(set(facets[i]) & set(facets[j])) == d - 1 else INF) for j in range(m)] for i in range(m)]
    for k in range(m):
        for i in range(m):
            for j in range(m):
                if D[i][k] + D[k][j] < D[i][j]:
                    D[i][j] = D[i][k] + D[k][j]
    return max(max(row) for row in D)


def normal_bfs(facets, d):
    adj = dual_adjacency(facets, d)
    for sigma in faces_of(facets):
        S = {i for i, f in enumerate(facets) if sigma <= set(f)}
        if S and len(bfs_dist(adj, next(iter(S)), S)) != len(S):
            return False, sigma
    return True, None


def normal_unionfind(facets, d):
    verts = sorted({v for f in facets for v in f})
    sigmas = [()] + [c for r in range(1, d + 1) for c in combinations(verts, r)]
    for sigma in sigmas:
        S = [i for i, f in enumerate(facets) if set(sigma) <= set(f)]
        if not S:
            continue
        parent = {i: i for i in S}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i, j in combinations(S, 2):
            if len(set(facets[i]) & set(facets[j])) == d - 1:
                parent[find(i)] = find(j)
        if len({find(i) for i in S}) != 1:
            return False
    return True


def link(faces, sigma):
    return {tau for tau in faces if not (tau & sigma) and (tau | sigma) in faces}


def minimal_nonfaces(cx):
    verts = sorted({v for t in cx for v in t})
    top = max((len(t) for t in cx), default=0) + 1
    out = []
    for r in range(2, top + 1):
        for M in combinations(verts, r):
            M = frozenset(M)
            if M not in cx and all(M - {v} in cx for v in M):
                out.append(M)
    return out


def flag_by_nonfaces(cx):
    return all(len(M) == 2 for M in minimal_nonfaces(cx))


def flag_by_cliques(cx):
    """Flag iff every clique of the 1-skeleton is a face (the complex equals the clique complex of its 1-skeleton)."""
    verts = sorted({v for t in cx for v in t})
    edges = {t for t in cx if len(t) == 2}
    top = max((len(t) for t in cx), default=0) + 1
    for r in range(3, top + 1):
        for C in combinations(verts, r):
            if all(frozenset(e) in edges for e in combinations(C, 2)) and frozenset(C) not in cx:
                return False
    return True


def fd(faces, flagtest):
    bad = [len(s) for s in faces if not flagtest(link(faces, s))]
    return 1 + (max(bad) if bad else -1), bad


def main():
    n, d = 7, 3
    faces = faces_of(FACETS)
    check("the 10 facets are distinct 3-sets on the vertex set {0,...,6}, so Delta is pure 2-dimensional with n = 7, d = 3",
          len(set(map(frozenset, FACETS))) == 10 and all(len(f) == 3 for f in FACETS) and {v for f in FACETS for v in f} == set(range(7))
          and all(not any(set(f) < set(g) for g in FACETS) for f in FACETS))
    adj = dual_adjacency(FACETS, d)
    dm, pair = diameter_bfs(adj)
    check("dual graph diameter = 5 by BFS, attained between facets 012 and 345", dm == 5 and bfs_dist(adj, 0)[5] == 5)
    check("dual graph diameter = 5 by Floyd-Warshall", diameter_floyd(FACETS, d) == 5)
    check("diam = 5 > 4 = n - d: the Hirsch bound fails", dm > n - d)
    ok_bfs, _ = normal_bfs(FACETS, d)
    check("Delta is normal: for every face, including the empty one, the facets containing it are connected (BFS)", ok_bfs)
    check("Delta is normal (union-find over all subsets of at most 3 vertices)", normal_unionfind(FACETS, d))
    mnf = minimal_nonfaces(faces)
    print("      minimal nonfaces of Delta with more than two elements:", sorted(sorted(M) for M in mnf if len(M) > 2))
    check("Delta has exactly twelve minimal nonfaces with more than two elements, all of size three (013 among them)",
          sorted(len(M) for M in mnf if len(M) > 2) == [3] * 12 and frozenset((0, 1, 3)) in mnf)
    fd_a, bad_a = fd(faces, flag_by_nonfaces)
    fd_b, bad_b = fd(faces, flag_by_cliques)
    check("only the empty face has a non-flag link (Delta itself), by both flag tests", bad_a == [0] and bad_b == [0])
    check("fd(Delta) = 1 by both flag tests", fd_a == fd_b == 1)
    check("consistent with the paper's Main Theorem B for locally flag normal complexes: diam = 5 <= 2(n - d) = 8", dm <= 2 * (n - d))

    # ---- shape of the witness: a triangulated surface with boundary
    kinds = {}
    for v in range(7):
        E = [tuple(sorted(set(f) - {v})) for f in FACETS if v in f]
        deg = {}
        for a, b in E:
            deg[a] = deg.get(a, 0) + 1
            deg[b] = deg.get(b, 0) + 1
        lk_adj = {u: [w for e in E for w in e if u in e and w != u] for u in deg}
        conn = len(bfs_dist(lk_adj, next(iter(lk_adj)))) == len(lk_adj)
        ones = sum(1 for x in deg.values() if x == 1)
        kinds[v] = "cycle" if conn and ones == 0 and set(deg.values()) == {2} else "path" if conn and ones == 2 and set(deg.values()) <= {1, 2} else "other"
    edges = {e for f in FACETS for e in combinations(f, 2)}
    boundary = sorted(e for e in edges if sum(1 for f in FACETS if set(e) <= set(f)) == 1)
    print("      vertex links:", kinds, " boundary edges:", boundary)
    check("every vertex link is a path, except vertex 6 whose link is a 4-cycle; every edge lies in one or two triangles (a surface with boundary)",
          kinds == {0: "path", 1: "path", 2: "path", 3: "path", 4: "path", 5: "path", 6: "cycle"}
          and all(1 <= sum(1 for f in FACETS if set(e) <= set(f)) <= 2 for e in edges))
    check("18 edges, Euler characteristic 7 - 18 + 10 = -1, and the 6 boundary edges form the two triangles 014 and 235",
          len(edges) == 18 and 7 - len(edges) + 10 == -1 and boundary == [(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5)])

    # ---- planted defects
    two = [(0, 1, 2), (0, 3, 4)]
    check("plant: two triangles sharing one vertex are rejected as not normal by both tests",
          not normal_bfs(two, 3)[0] and not normal_unionfind(two, 3))
    bdry = faces_of([(0, 1), (1, 2), (0, 2)])
    full = faces_of([(0, 1, 2)])
    check("plant: the boundary of a triangle is not flag and the full triangle is, by both tests",
          not flag_by_nonfaces(bdry) and not flag_by_cliques(bdry) and flag_by_nonfaces(full) and flag_by_cliques(full))
    path = [(0, 1, 2), (1, 2, 3), (2, 3, 4)]
    check("plant: a strip of three triangles on 5 vertices has diameter 2 = n - d by both diameter methods",
          diameter_bfs(dual_adjacency(path, 3))[0] == 2 == diameter_floyd(path, 3))
    extra = FACETS + [(2, 3, 4)]
    dm2 = diameter_bfs(dual_adjacency(extra, 3))[0]
    check("plant: adding the facet 234 changes the diameter (it is %s), so the diameter test reads the facet list" % dm2, dm2 != 5)

    print("%d of %d checks passed" % (sum(OK), len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
