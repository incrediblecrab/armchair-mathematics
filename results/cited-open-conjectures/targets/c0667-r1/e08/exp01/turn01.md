```python
from functools import lru_cache

S = 1 << 96
logged_L = (605434466932, 247167586112, 100905744488, 41194597685,
            16817624080, 6865766280, 2802937346)

# Squared off-diagonal entries of the path obtained by grouping each
# cluster of sibling leaves. All omitted adjacency eigenvalues are zero.
def comet(k, ell):
    return ((k,) if k else ()) + (1,) * (ell - 1) + ((k,) if k else ())

def broom(k, t):
    return ((k,) if k else ()) + (1,) * (t - 1)

def above(weights, a):
    # Number of quotient eigenvalues strictly above a/S, by Sturm variation.
    # D_j is S^j times the j-th leading principal determinant.
    prev, cur = 1, a
    sign = 1
    changes = 0
    if cur:
        sign = 1 if cur > 0 else -1
        changes = int(sign < 0)
    for w in weights:
        prev, cur = cur, a * cur - w * S * S * prev
        if cur:
            nxt = 1 if cur > 0 else -1
            changes += nxt != sign
            sign = nxt
    return changes

@lru_cache(None)
def root_floor(weights, rank):
    lo, hi = 0, 8 * S
    assert above(weights, lo) >= rank and above(weights, hi) < rank
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if above(weights, mid) >= rank:
            lo = mid
        else:
            hi = mid
    # Valid also if the eigenvalue equals the upper endpoint exactly.
    return lo

print("n k  ceil_bound(2^80 G_n)  unrejected (k,shorter spine length,classification)")
for n in range(21, 50):
    roots = {}
    for k in range((n - 2) // 2 + 1):
        w = comet(k, n - 2*k)
        roots[k] = (root_floor(w, 1), root_floor(w, 2))
    kbest = min(roots, key=lambda k: roots[k][0] - roots[k][1])
    d = roots[kbest][0] - roots[kbest][1]
    assert all(a-b-1 > d+1 for k, (a,b) in roots.items() if k != kbest)
    U80 = (d + 1 + (1 << 16) - 1) >> 16
    U = U80 << 16
    if 35 <= n <= 41:
        L = logged_L[n-35] << 32
        U = (logged_L[n-35] + 2) << 32
        assert L <= d-1 and d+1 < U
    # These two comparisons extend the lambda_2 > 2 contender argument
    # in the proof of Lemma 5.1 to every order in this run.
    assert U*n*n < S and 162*U < S

    remaining = []
    for k, (a,b) in roots.items():
        ell = n - 2*k
        for t in range(1, ell//2 + 1):
            # The shorter cut limb is an induced subtree of the longer.
            # Test lambda_1 >= min(r1,r2)+U, WITHOUT using lambda_2 < min(r1,r2).
            h = broom(k, t)
            if above(h, a-U) == 0:
                continue
            assert above(h, a+1-U) > 0, ("refine cut comparison", n,k,t)
            if k != kbest:
                label = "ranked loss"
            elif 2*t == ell:
                label = "winning central edge"
            elif 2*t+1 == ell:
                # Deleting the middle vertex gives two identical limbs;
                # interlacing pins lambda_2 to their common radius.
                label = "winning equality cut"
            else:
                label = "winning off-center cut"
            remaining.append((k,t,label))
    print(n, kbest, U80, remaining, flush=True)
```
