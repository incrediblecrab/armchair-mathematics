```python
from itertools import combinations, permutations
from math import comb
import numpy as np

def census(r, q):
    E = list(combinations(range(r + 1), 2))
    t, L, K = len(E), r * (2*q - 1), r*q
    inside = E[r:]
    assert all(i == 0 for i, j in E[:r])
    Y = np.indices((q,)*len(inside), dtype=np.int16).reshape(len(inside), -1).T
    # If all labeled degrees vanish mod q, the total edge count is
    # minus the number of internal edges mod q.
    Y = Y[Y.sum(axis=1) % q == 0]
    inc = np.array([[int(v in e) for v in range(1, r+1)]
                    for e in inside], dtype=np.int16)
    star = (-(Y @ inc)) % q  # unique possible count on each 0-v edge
    F = np.concatenate((star, Y), axis=1)
    sizes = F.sum(axis=1)
    assert not np.any(sizes == q)
    factors = F[sizes == K]
    X = np.ascontiguousarray(factors.T, dtype=np.intp)
    print("r,q", (r,q), "unbounded-host patterns with each x_e < q:",
          "size q:", 0, "size rq:", len(factors), flush=True)

    # Prove neither the products nor the positive sums below overflow uint64.
    assert comb(q-1, (q-1)//2)**t < 2**64
    lo = max(0, L - len(inside)*(q-1))
    hi = min(L, r*(q-1))
    def degree_bound(d):
        return sum(comb(d, j)*comb(L-d, K-j)
                   for j in range(0, min(d,K)+1, q) if 0 <= K-j <= L-d)
    assert max(map(degree_bound, range(lo,hi+1))) < 2**64
    choose = np.array([[comb(a,x) if x <= a else 0 for x in range(q)]
                       for a in range(q)], dtype=np.uint64)

    ei = {e:i for i,e in enumerate(E)}
    actions = np.array([[ei[tuple(sorted((p[i],p[j])))] for i,j in E]
                        for p in permutations(range(r+1))])
    deficit = t*(q-1)-L
    def profiles(d, k, prefix=()):
        if not k:
            if not d:
                yield bytes(prefix)
            return
        for a in range(max(0,d-(k-1)*(q-1)), min(q-1,d)+1):
            yield from profiles(d-a, k-1, prefix+(a,))

    seen, hist, example = set(), {}, {}
    reps = 0
    for ds in profiles(deficit,t):
        if ds in seen:
            continue
        d = np.frombuffer(ds,dtype=np.uint8)
        orbit = {row.tobytes() for row in d[actions]}
        seen.update(orbit)
        reps += 1
        m = tuple(q-1-int(a) for a in d)
        w = choose[m[0], X[0]]
        for a, xs in zip(m[1:],X[1:]):
            w *= choose[a,xs]
        N = int(w.sum(dtype=np.uint64))
        hist[N] = hist.get(N,0)+len(orbit)
        if N not in example:
            nz = np.flatnonzero(w)
            example[N] = (m, tuple(map(int,factors[nz[0]])) if len(nz) else None)
    a = [1]+[0]*deficit
    for _ in E:
        a = [sum(a[max(0,j-q+1):j+1]) for j in range(deficit+1)]
    assert sum(hist.values()) == len(seen) == a[-1]
    print("labeled profiles",len(seen),"orbits",reps,
          "distinct N_rq values",len(hist),"N_rq = 0 profiles",hist.get(0,0))
    for label, N in (("minimum",min(hist)),("maximum",max(hist))):
        m, x = example[N]
        # Independent indexed-subsequence recurrence with Python integers.
        dp = np.zeros((K+1,)+(q,)*r, dtype=object)
        dp[(0,)*(r+1)] = 1
        for (i,j), copies in zip(E,m):
            axes = tuple(v for v in (i,j) if v)
            for _ in range(copies):
                dp[1:] += np.roll(dp[:-1], (1,)*len(axes), axis=axes)
        assert dp[(K,)+(0,)*r] == N and dp[(q,)+(0,)*r] == 0
        print(label,"N_rq",N,"attained by",hist[N],"labeled profiles;",
              "example lex m",m,"one zero-sum lex x",x,flush=True)

census(4,9)
census(5,3)
```
