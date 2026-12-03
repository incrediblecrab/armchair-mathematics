```python
from itertools import combinations, combinations_with_replacement
from math import comb
from functools import lru_cache
import networkx as nx
import numpy as np

def add(A, u, v):
    A[u] |= 1 << v
    A[v] |= 1 << u

def repaired(A, u, v):
    B = A.copy()
    add(B, u, v)
    return B

def nonedges(A):
    return [(u, v) for u, v in combinations(range(len(A)), 2)
            if not (A[u] >> v) & 1]

def target(A):
    def extend(v, remaining, need):
        if not need:
            return (v,)
        choices = A[v] & remaining
        while choices:
            bit = choices & -choices
            choices ^= bit
            path = extend(bit.bit_length()-1, remaining ^ bit, need-1)
            if path:
                return (v,) + path
    eligible = [u for u, mask in enumerate(A) if mask.bit_count() >= 8]
    for q in combinations(eligible, 4):
        common = (1 << len(A)) - 1
        for v in q:
            if not (common >> v) & 1:
                break
            common &= A[v]
        else:
            if common.bit_count() >= 5:
                starts = common
                while starts:
                    bit = starts & -starts
                    starts ^= bit
                    path = extend(bit.bit_length()-1, common ^ bit, 4)
                    if path:
                        return q, path
    return None

# Independent certificate: minimum required C-C edges across every placement
# of the nine target roles with at most seven roles in C and 0 or 1 I-I edges.
H = [(u, v) for u, v in combinations(range(9), 2) if u < 4 or v == u+1]
assert len(H) == 30
role_min = {}
for I in range(1 << 9):
    if 9 - I.bit_count() > 7:
        continue
    ii = sum((I >> u) & (I >> v) & 1 for u, v in H)
    cc = sum(((~I) >> u) & ((~I) >> v) & 1 for u, v in H)
    if ii <= 1:
        role_min[ii] = min(role_min.get(ii, 31), cc)
print("minimum required cover edges by I-I target edge count:", role_min)

covers = [g for g in nx.graph_atlas_g() if len(g) == 7]
assert len(covers) == 1044
print("unlabeled covers:", len(covers))

def packed(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

@lru_cache(None)
def automorphisms(k):
    g = covers[k]
    return tuple(tuple(f[v] for v in range(7)) for f in
                 nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())

for m in (9, 10, 11):
    n, p = m+4, m-3
    path_sat = (5*m+1)//6
    rhs = 6+4*m+path_sat
    cap = rhs-1
    R = np.array([tuple(t.count(i) for i in range(8)) for t in
                  combinations_with_replacement(range(8), p)], dtype=np.int16)
    assert len(R) == comb(p+7, 7)
    allrows = (1 << len(R))-1
    eq = {(i,j): packed(R[:,i] == R[:,j])
          for i in range(7) for j in range(7) if i != j}

    @lru_cache(None)
    def fixed(perm):
        b = allrows
        for i,j in enumerate(perm):
            if i != j:
                b &= eq[i,j]
        return b

    raw = marked = covers_used = envelope_tests = at_cap = 0
    best = comb(n,2)+1
    for k,g in enumerate(covers):
        ec = g.number_of_edges()
        if ec+6*p > cap:
            continue
        deg = np.array([g.degree(v) for v in range(7)]) + p - R[:,:7]
        cost = ec + 6*p + R[:,7]
        ok = (cost <= cap) & np.all((deg >= 6) & (deg <= n-2), axis=1)
        if not ok.any():
            continue

        # A single envelope checks all multiplicities without assuming their
        # repairs are equivalent: fill every spoke. A spoke repair is then
        # already present; a cover repair needs that same edge; and all I-I
        # repairs of the envelope are isomorphic. Absence descends to subgraphs.
        A = [0]*n
        for u,v in g.edges():
            add(A,u,v)
        for u in range(7):
            for v in range(7,n):
                add(A,u,v)
        edits = [(u,v) for u,v in combinations(range(7),2)
                 if not g.has_edge(u,v)] + [(7,8)]
        assert target(A) is None, (m,k,"base")
        for u,v in edits:
            assert target(repaired(A,u,v)) is None, (m,k,u,v)
        envelope_tests += 1+len(edits)
        covers_used += 1
        raw += int(ok.sum())

        # Burnside quotient only by actual automorphisms of this cover.
        b, c = packed(ok), packed(ok & (cost == cap))
        perms = automorphisms(k)
        a1 = sum((b & fixed(pi)).bit_count() for pi in perms)
        a2 = sum((c & fixed(pi)).bit_count() for pi in perms)
        assert a1 % len(perms) == a2 % len(perms) == 0
        marked += a1//len(perms)
        at_cap += a2//len(perms)
        best = min(best, comb(n,2)-int(cost[ok].max()))

    # Attaining example: complete spokes, C a path plus isolates.
    A = [0]*n
    for u in range(cap-7*p):
        add(A,u,u+1)
    for u in range(7):
        for v in range(7,n):
            add(A,u,v)
    assert min(x.bit_count() for x in A) >= 6 and max(x.bit_count() for x in A) < n-1
    missing = nonedges(A)
    assert target(A) is None and comb(n,2)-len(missing) == cap
    failures = sum(target(repaired(A,u,v)) is None for u,v in missing)
    assert failures == len(missing) == best

    # Positive control at the benchmark, tested on each individual nonedge.
    B = [0]*n
    for u,v in combinations(range(n),2):
        if u < 4 or (u,v) in ((4,5),(6,7),(6,8),(6,9)) or (u == 7 and v >= 10):
            add(B,u,v)
    control = nonedges(B)
    assert target(B) is None and comb(n,2)-len(control) == rhs
    assert all(target(repaired(B,u,v)) is not None for u,v in control)
    print(dict(m=m,n=n,path_sat=path_sat,benchmark=rhs,inclusive_cap=cap,
               covers_used=covers_used,raw_profiles=raw,marked_cover_orbits=marked,
               envelope_tests=envelope_tests,min_failed_repairs=best,
               minimizer_orbits=at_cap,example_cover_path_edges=cap-7*p,
               successful_positive_control_repairs=len(control)), flush=True)
```
