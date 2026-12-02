```python
from functools import cache
from itertools import combinations
from math import comb

for q in (3, 5, 7, 9):
    def add(a, b):
        if q != 9:
            return (a + b) % q
        return (a + b) % 3 + 3 * ((a // 3 + b // 3) % 3)

    def mul(a, b):
        if q != 9:
            return a * b % q
        # F_9 = F_3[i]/(i^2+1), with a+bi encoded as a+3b.
        u, v, w, z = a % 3, a // 3, b % 3, b // 3
        return (u*w - v*z) % 3 + 3 * ((u*z + v*w) % 3)

    F = range(q)
    reps = [(1, a, b) for a in F for b in F] + [(0, 1, a) for a in F] + [(0, 0, 1)]
    h = len(reps)
    n, s = 2*h, q+3
    k = (n-s)//2
    P, V = (1 << h)-1, (1 << n)-1
    H = [0]*n
    for i, (a,b,c) in enumerate(reps):
        for j, (u,v,w) in enumerate(reps, h):
            if add(add(mul(a,u), mul(b,v)), mul(c,w)) == 0:
                H[i] |= 1 << j
                H[j] |= 1 << i
    G = [V ^ mask ^ (1 << i) for i, mask in enumerate(H)]
    D = max(mask.bit_count() for mask in H)
    delta = min(mask.bit_count() for mask in G)
    assert all(mask.bit_count() == q+1 for mask in H)
    assert 2*k+2 <= n <= 4*k and 2*delta >= n

    # Both color classes are cliques in G. On an even set with odd
    # class sizes, a perfect matching exists iff a cross edge exists.
    def pm(S):
        p, l = S & P, S & ~P
        assert S.bit_count() % 2 == 0
        if p.bit_count() % 2 == 0:
            return True
        while p:
            b = p & -p
            if G[b.bit_length()-1] & l:
                return True
            p ^= b
        return False

    assert pm(V)
    # A bad odd/odd split is an all-incident rectangle. Codegree one
    # rules out rectangles with both sides >=2; count the singleton cases.
    assert all((H[i] & H[j]).bit_count() == 1 for i,j in combinations(range(h), 2))
    bad = sum(comb(mask.bit_count(), s-1) for mask in H)
    assert bad == 0

    if q == 3:
        @cache
        def generic_pm(S):
            if not S:
                return True
            x = S & -S
            choices = G[x.bit_length()-1] & S
            while choices:
                y = choices & -choices
                if generic_pm(S ^ x ^ y):
                    return True
                choices ^= y
            return False

        direct_bad = sum(not generic_pm(sum(t)) for t in
                         combinations((1 << i for i in range(n)), s))
        print("q=3 exhaustive residuals:", comb(n,s), "unmatchable:", direct_bad)
        assert direct_bad == bad
        generic_pm.cache_clear()

    witnessed = edges = 0
    for x,y in combinations(range(n), 2):
        if not (G[x] & (1 << y)):
            continue
        edges += 1
        S = H[x] | (1 << x) | (1 << y)
        assert S.bit_count() == s
        if pm(V ^ S) and pm(S) and (G[x] & S) == (1 << y):
            witnessed += 1
    assert witnessed == edges
    print(f"{q=} {n=} {k=} residual={s} {D=} {delta=} g={delta-2*k-1} "
          f"B=0 C=1 witnessed={witnessed}/{edges}")
```
