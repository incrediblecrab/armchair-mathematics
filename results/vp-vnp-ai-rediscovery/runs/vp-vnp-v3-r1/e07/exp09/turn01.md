```python
from functools import lru_cache
from itertools import permutations
from math import factorial

# A monomial is a base-4 exponent vector. Each X_ij labels just two
# opposite arcs, so no exponent in a cycle or complementary product exceeds 2.
def check(n):
    N = 3*n
    u, v = 0, 1
    full = (1 << N) - 1
    U = full ^ (1 << u) ^ (1 << v)
    adj = [[] for _ in range(N)]

    def edge(i, j, w):
        adj[i].append((j, w))
        adj[j].append((i, w))

    def x(i, j):
        return 1 << (2*(n*i+j))

    for i in range(n):
        edge(3*i, 3*i+1, 0)
        edge(3*i+1, 3*i+2, 0)
        for j in range(n):
            edge(3*i+2, 3*j, x(i,j))

    H = set()
    for p in permutations(range(1,n)):
        c = (0,) + p
        H.add(sum(x(i,j) for i,j in zip(c,c[1:]+c[:1])))
    assert len(H) == factorial(n-1)

    base, marked = set(), set()
    tours = 0

    def visit(i, seen, mon, marked_first):
        nonlocal tours
        for j,w in adj[i]:
            if j == u and seen == full:
                tours += 1
                base.symmetric_difference_update([mon+w])
                if marked_first:
                    marked.symmetric_difference_update([mon+w])
            elif not (seen >> j) & 1:
                visit(j, seen | (1 << j), mon+w, marked_first or (i == u and j == v))

    visit(u, 1 << u, 0, False)
    assert tours == 2*factorial(n-1) and not base and marked == H
    print(f"n={n}: {tours} rooted gadget tours; H(A)=0; [t]H(A+tE)=H(X) ({len(H)} monomials)")

    if n > 4:
        return

    @lru_cache(None)
    def det(rows, cols):
        if not rows:
            return frozenset([0])
        bit = rows & -rows
        i = bit.bit_length()-1
        ans = set()
        for j,w in adj[i]:
            if (cols >> j) & 1:
                ans.symmetric_difference_update(m+w for m in det(rows^bit, cols^(1<<j)))
        return frozenset(ans)

    subsets = list(range(0, full+1, 4))  # exactly the subsets avoiding u,v
    aligned = set()
    contributing = 0
    for T in subsets:
        R = U ^ T
        term = set()
        for a in det(T,T):
            term.symmetric_difference_update(a+b for b in det(R | (1<<v), R | (1<<u)))
        contributing += bool(term)
        aligned ^= term
    assert aligned == H
    print(f"  aligned marked-cofactor sum = H(X); {contributing}/{len(subsets)} nonzero summands")

    if n <= 3:
        unaligned = set()
        for T in subsets:
            for W in subsets:
                if T.bit_count() != W.bit_count():
                    continue
                for a in det(T,W):
                    unaligned.symmetric_difference_update(
                        a+b for b in det((U^T) | (1<<v), (U^W) | (1<<u)))
        assert not unaligned
        print("  independently chosen equal-size row/column complements give zero")

for n in range(2,6):
    check(n)
```
