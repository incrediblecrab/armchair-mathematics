```python
from itertools import islice
from math import gcd
from collections import defaultdict, deque
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def shifts(m, n):
    full = (1 << n) - 1
    return [((m << t) & full) | (m >> (n - t)) for t in range(n)]

def mask(points):
    return sum(1 << x for x in set(points))

def conflicts(C, covers):
    # Output H=C\D. It conflicts iff D contains none of the deficits C\T.
    minimal = []
    for R in sorted({C & ~T for T in covers}, key=int.bit_count):
        if not any(R & A == A for A in minimal):
            minimal.append(R)
    if 0 in minimal:
        return
    singles = mask(R.bit_length() - 1 for R in minimal if R.bit_count() == 1)
    bigger = [R for R in minimal if R.bit_count() > 1]
    def walk(D, available):
        yield C ^ D
        while available:
            b = available & -available
            available ^= b
            d = D | b
            if not any(d & R == R for R in by_bit[b]):
                yield from walk(d, available)
    free = C & ~singles
    by_bit = {1 << i: [R for R in bigger if R & (1 << i)]
              for i in range(C.bit_length()) if free & (1 << i)}
    yield from walk(0, free)

def test(n, L, r, C):
    T = shifts(C, n)
    E = sorted({(1 << x) | (1 << ((x + d) % n))
                for x in range(n) for d in range(r + 1)} - {0})
    E = [X for X in E if X & ~C]
    k = len(E)
    rows, cols, ids, starts = [], [], {}, [0]
    for X in E:
        row = list(islice(conflicts(C, [t for t in T if X & ~t == 0]), k))
        assert len(row) == len(set(row))
        rows.append(row)
        cols.extend(ids.setdefault(H, len(ids)) for H in row)
        starts.append(len(cols))
    graph = csr_matrix(([1] * len(cols), cols, starts), shape=(k, len(ids)))
    match = maximum_bipartite_matching(graph, perm_type="column")
    nu = sum(int(j >= 0) for j in match)
    assert len(match) == k and len({j for j in match if j >= 0}) == nu
    if nu < k:
        owner = {j: i for i, j in enumerate(match) if j >= 0}
        J = {i for i, j in enumerate(match) if j < 0}
        todo = deque(J)
        while todo:
            i = todo.popleft()
            for H in rows[i]:
                j = ids[H]
                assert j in owner
                if owner[j] not in J:
                    J.add(owner[j])
                    todo.append(owner[j])
        Xs = sorted(E[i] for i in J)
        N = {H for X in Xs for H in conflicts(C, [t for t in T if not X & ~t])}
        assert len(Xs) - len(N) == k - nu
        assert all(any(not ((X | Y) & ~t) for t in T) for X in Xs for Y in Xs)
        print("WITNESS n,L,r,C(mask),J(masks),N(masks):", n,L,r,C,Xs,sorted(N))
        print("family_size,canonical_size,|E|,nu:", (1 << C.bit_count())+k-nu,
              1 << C.bit_count(),k,nu, flush=True)
        return True
    return k, min(map(len, rows))

for q, base in [(2,[0,1,3]), (3,[0,1,3,9]), (4,[0,1,4,14,16]),
                (5,[0,1,3,8,12,18])]:
    n = q*q+q+1
    assert len(base) == q+1 and len({(a-b)%n for a in base for b in base}) == n
    # Translation and reflection of the line preserve the whole experiment.
    lines = set()
    for u in range(1,n):
        if gcd(u,n) == 1:
            lines.add(min(tuple(sorted((s*u*(a-b))%n for a in base))
                          for s in (-1,1) for b in base))
    stats = defaultdict(list)
    for L in sorted(lines):
        C = mask(L)
        for r in range(1,n):
            C |= shifts(mask(L), n)[r]
            if C.bit_count() == n:
                break
            result = test(n,L,r,C)
            if result is True:
                raise SystemExit
            stats[r].append((C.bit_count(), *result))
    print("q,inequivalent_lines,instances:",q,len(lines),sum(map(len,stats.values())))
    print("r : (#cases, |E| range, #min_degree>=|E|); every matching saturates E")
    print({r:(len(v),(min(k for c,k,d in v),max(k for c,k,d in v)),
              sum(d==k for c,k,d in v)) for r,v in stats.items()}, flush=True)
```
