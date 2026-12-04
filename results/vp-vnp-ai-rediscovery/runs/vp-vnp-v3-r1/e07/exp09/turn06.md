```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, combinations
from math import comb

# Over F2: a polynomial is its set of monomials. Encode X exponents in
# base 4, and recover the y exponents by summing X exponents within rows.
def toggle(s, x):
    if x in s:
        s.remove(x)
    else:
        s.add(x)

def det(adj, rows, cols):
    @lru_cache(None)
    def rec(r, c):
        if not r:
            return frozenset([0])
        b = r & -r
        ans = set()
        for j, w in adj[b.bit_length()-1]:
            if c & (1 << j):
                for v in rec(r ^ b, c ^ (1 << j)):
                    toggle(ans, v+w)
        return frozenset(ans)
    return rec(rows, cols)

for n in range(2, 8):
    def x(i, j):
        return 1 << (2*(n*i+j))
    def deg(m):
        return tuple(sum((m >> (2*(n*i+j))) & 3 for j in range(n)) for i in range(n))

    # B_0j = y_0 X_0j and B_ij = y_i X_ij + y_j X_ji for i != 0.
    B = [[(j,x(i,j)) for j in range(n)] +
         ([(j,x(j,i)) for j in range(n)] if i else []) for i in range(n)]
    full = (1 << n)-1
    D = det(B,full,full)
    H = set()
    for c in permutations(range(1,n)):
        v = (0,)+c
        H.add(sum(x(i,j) for i,j in zip(v,v[1:]+v[:1])))
    hist = Counter(map(deg,D))
    assert {m for m in D if deg(m)==(1,)*n} == H

    if n <= 5:
        G = [[] for _ in range(3*n)]
        def edge(i,j,w):
            G[i].append((j,w))
            G[j].append((i,w))
        for i in range(n):
            edge(3*i,3*i+1,0)
            edge(3*i+1,3*i+2,0)
            for j in range(n):
                edge(3*i+2,3*j,x(i,j))
        allg = (1 << (3*n))-1
        assert det(G,allg^1,allg^2) == D  # delete row a0, column b0

    # Every balanced ternary degree pattern with d0=1 is actually present.
    pats = {(1,)+d for d in product(range(3),repeat=n-1) if sum(d)==n-1}
    assert {d for d in hist if d[0]==1} == pats

    # Thus scalar-evaluation readouts must give these moments on pairs
    # of k-subsets, where their required matrix is complement-permutation.
    k = (n-1)//2
    ss = list(map(set,combinations(range(1,2*k+1),k)))
    for S in ss:
        for T in ss:
            d = (1,)+tuple(int(i in S)+int(i in T) for i in range(1,2*k+1))+(1,)*(n-1-2*k)
            assert d in pats and ((d==(1,)*n) == S.isdisjoint(T))
    print(f"n={n}: det size {n}, {len(D)} monomials, {len(H)} survive; "
          f"{len(pats)} realized root-balanced patterns; moment rank {comb(2*k,k)}"
          + ("; full gadget cofactor agrees" if n<=5 else ""))
```
