```python
from functools import lru_cache
from itertools import combinations, permutations

# Generic symbolic arithmetic over F_2. A monomial key uses one hex digit
# per exponent; no exponent in these products exceeds max(2,m) <= 4.
def mul(p, q):
    out = set()
    for x in p:
        out.symmetric_difference_update(x + y for y in q)
    return out

def times(ps):
    out = {0}
    for p in ps:
        out = mul(out, p)
    return out

def subsets(v):
    return [s for j in range(len(v)+1) for s in combinations(v, j)]

def cycles(v):
    for tail in permutations(v[1:]):
        p = v[:1] + tail
        yield tuple(zip(p, p[1:] + p[:1]))

def check(n, m):
    old, new = tuple(range(m)), tuple(range(m, n))
    tags = subsets(new)
    tagshift = 4*n*n

    def edge(i, j):
        return 1 << (4*(n*i+j))

    def tag(J):
        return sum(1 << (tagshift+4*(v-m)) for v in J)

    @lru_cache(None)
    def minor(I, J):
        assert len(I) == len(J)
        return {sum(edge(i,j) for i,j in zip(I,p)) for p in permutations(J)}

    # Q(I,J) is the bordered determinant with old rows I, old columns J
    # and all new indices. Each new row is its identity row plus t_v
    # times its X row. Expanding those rows gives this squarefree sum.
    @lru_cache(None)
    def Q(I, J):
        return {tag(K)+m0 for K in tags for m0 in minor(I+K, J+K)}

    D = Q((), ())
    N = {(i,j): Q((i,), (j,)) for i in old for j in old}
    # The Schur complement is M=N/D. Test P=D^2 H(M) without division.
    P = set()
    for U in subsets(old[1:]):
        S = (old[0],) + U
        T = tuple(i for i in old if i not in S)
        P ^= mul(Q(S,S), Q(T,T))
    HN = set()
    for c in cycles(old):
        HN ^= times(N[e] for e in c)
    assert times([HN]+[D]*max(0,2-m)) == times([P]+[D]*max(0,m-2))

    assert all(((p >> (tagshift+4*i)) & 15) <= 2
               for p in P for i in range(n-m))
    all_tags = tag(new) >> tagshift
    coeff = {p % (1 << tagshift) for p in P if p >> tagshift == all_tags}
    H = {sum(edge(i,j) for i,j in c) for c in cycles(old+new)}
    assert coeff == H
    print(f"old={m}, new={n-m}: {len(P)} terms in D²H(M), "
          f"{len(coeff)} all-tags terms, both identities exact")

for n in range(2, 6):
    for m in range(1, n):
        check(n, m)
```
