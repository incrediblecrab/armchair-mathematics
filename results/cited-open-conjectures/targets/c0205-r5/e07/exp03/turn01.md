```python
from itertools import combinations
from collections import Counter

def experiment(k, m):
    # Bags 0,...,m-1 are X; bags m,...,2m-1 are Y.
    # Vertex k*i+j has label j in bag i. Bundles preserve labels.
    n = 2*k*m
    V = range(n)
    full = (1 << n) - 1
    A = {(u, v) for u in V for v in V if u != v and u//k == v//k}

    def bundle(i, t):
        return {(k*i+j, k*t+j) for j in range(k)}

    chords = set().union(*(bundle(m+i, i) for i in range(m)))
    ret = bundle(2*m-1, 0)
    A.update(chords)
    for i in range(2*m):
        A.update(bundle(i, (i+1) % (2*m)))

    out, inc = [0]*n, [0]*n
    for u, v in A:
        out[u] |= 1 << v
        inc[v] |= 1 << u
    X = {u for u in V if out[u].bit_count() == k}
    Y = {u for u in V if inc[u].bit_count() == k}
    H = {(u,v) for u,v in A if u not in X and v not in Y}
    q = sum(u in X and v in Y for u,v in A)

    lives = [full ^ sum(1 << v for v in S)
             for r in range(k) for S in combinations(V, r)]

    def reaches_all(adj, live):
        seen = todo = live & -live
        while todo and seen != live:
            bit = todo & -todo
            new = adj[bit.bit_length()-1] & (live ^ seen)
            seen |= new
            todo = (todo ^ bit) | new
        return seen == live

    def first_bad(removed):
        f, b = out.copy(), inc.copy()
        for u, v in removed:
            f[u] &= ~(1 << v)
            b[v] &= ~(1 << u)
        for live in lives:
            if not (reaches_all(f, live) and reaches_all(b, live)):
                return full ^ live
        return None

    base_bad = first_bad(())
    assert base_bad is None, (k, m, "original fails", base_bad)
    disp, sigma = set(), Counter()
    for u, v in sorted(A):
        S = first_bad([(u,v)])
        if S is None:
            disp.add((u,v))
            # Removing all other out-neighbors blocks u -> v in D-uv.
            upper = min(out[u].bit_count(), inc[v].bit_count()) - 1
            assert upper == k, (k, m, u, v, "unresolved sigma upper", upper)
            sigma[k] += 1
        else:
            # D-S is strong. The only possible cause is loss of u -> v.
            assert not (S & ((1 << u) | (1 << v)))
            sigma[S.bit_count()] += 1

    print(f"k={k} m={m} n={n} A={len(A)} deletion_sets={len(lives)} "
          f"b={len(X & Y)} p={n-len(X | Y)} q={q} h={len(H)} "
          f"critical={len(A)-len(disp)} dispensable={len(disp)} "
          f"H_diff_dispensable={len(H ^ disp)} sigma={dict(sorted(sigma.items()))} "
          f"strong_without_all_chords={first_bad(chords) is None} "
          f"strong_without_return_bundle={first_bad(ret) is None}", flush=True)

for k, ms in [(2, (2,3)), (3, range(2,7)), (4, (2,3,4)), (5, (2,))]:
    for m in ms:
        experiment(k, m)
```
