```python
from collections import Counter, defaultdict
from itertools import accumulate, combinations, product
from hashlib import sha256

def test(t):
    D = 4*t + 6
    boundary = (t, t, t, t, t, t+1)
    left = (t, t, 0, t, 0, t, 0, t, t+1)
    k = sum(boundary)
    vertices = [(c, i) for i in range(1, D+1) for c in range(1, 10) if (c+i) % 2]
    index = {v: j for j, v in enumerate(vertices)}
    w = [i for c, i in vertices]

    # Exponent a occupies a*i prefix bits in this vertex's private block.
    # Thus OR is lcm, and bit_count is exactly the weighted degree.
    masks, shift = [], 0
    for i in w:
        masks.append([((1 << (a*i))-1) << shift for a in range(D//i+1)])
        shift += i*(D//i)

    constraints = {}
    paths = 0
    for first in range(0, D+9, 2):
        for steps in product((-1, 1), repeat=8):
            cols = tuple(accumulate(steps, initial=first))
            if min(cols) < -1 or max(cols) > D+8:
                continue
            V = tuple(sorted(index[c, i] for c, i in enumerate(cols, 1) if 1 <= i <= D))
            if not V:
                continue
            paths += 1
            h = k+1-sum(b for b, i in zip(left, cols) if i <= 0)
            assert h >= 1
            constraints[V] = min(h, constraints.get(V, h))

    # Pure powers are minimal at their first violating exponent. Any mixed
    # minimal generator must stay strictly below every such pure power.
    pure = [D+1]*len(vertices)
    for V, h in constraints.items():
        for v in V:
            pure[v] = min(pure[v], h)
    cap = [min(D//i, h-1) for i, h in zip(w, pure)]
    candidates = {masks[v][h] for v, h in enumerate(pure) if w[v]*h <= D}

    for V, h in constraints.items():
        if h*min(w[v] for v in V) > D:
            continue
        V = V[::-1]  # heaviest first
        L = len(V)
        cost = [None]*L + [[0]]
        for j in reversed(range(L)):
            v = V[j]
            s = cost[j+1]
            cost[j] = (s + [s[-1]+a*w[v] for a in range(1, cap[v]+1)])[:h+1]

        def generate(j, need, budget, mask):
            if need >= len(cost[j]) or cost[j][need] > budget:
                return
            if need == 0:
                candidates.add(mask)
                return
            v = V[j]
            low = max(0, need-(len(cost[j+1])-1))
            for a in range(low, min(need, cap[v], budget//w[v])+1):
                generate(j+1, need-a, budget-a*w[v], mask | masks[v][a])
        generate(0, h, D, 0)

    gens = []
    for m in sorted(candidates, key=lambda x: (x.bit_count(), x)):
        if not any((g & m) == g for g in gens):
            gens.append(m)

    mu = {0: 1}
    for g in gens:
        delta = defaultdict(int)
        for u, s in mu.items():
            v = u | g
            if v.bit_count() <= D:
                delta[v] -= s
        for v, s in delta.items():
            new = mu.get(v, 0) + s
            if new:
                mu[v] = new
            else:
                mu.pop(v, None)
    actual = [0]*(D+1)
    for u, s in mu.items():
        actual[u.bit_count()] += s

    # Dividing the proposed product by U cancels its entire denominator.
    M = 2*k+10
    lam = [sum(boundary[i:]) for i in range(6)]
    factors = list(range(M, D+1, M))*5
    for i, j in combinations(range(1, 6), 2):
        for a in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+11-i-j):
            assert 0 < a < M
            for r in (a, M-a):
                factors.extend(range(r, D+1, M))
    predicted = [1]+[0]*D
    for r in factors:
        for d in range(D, r-1, -1):
            predicted[d] -= predicted[d-r]

    def term(c, i, a):
        return masks[index[c, i]][a]
    three = [term(2*j, 1, t) | term(2*j+1, 2, 1) | term(2*j+2, 1, t)
             for j in (1, 2, 3)]
    triple = three[0] | three[1] | three[2]
    assert triple.bit_count() == D and all(g in gens for g in three)

    top = sorted((u, s) for u, s in mu.items() if u.bit_count() == D)
    def decode(u):
        return tuple((c, i, (u & masks[v][-1]).bit_count()//i)
                     for v, (c, i) in enumerate(vertices) if u & masks[v][-1])
    audit = [(decode(u), s) for u, s in top]
    F = actual.copy()
    for i in w:
        for d in range(i, D+1):
            F[d] += F[d-i]

    print("t,k,M,D =", (t, k, M, D), "paths =", paths, "minimal generators =", len(gens))
    print("F/U nonzero coefficients:", [(d, a) for d, a in enumerate(actual) if a])
    print("discrepancies (degree, actual, predicted):",
          [(d, a, b) for d, (a, b) in enumerate(zip(actual, predicted)) if a != b])
    print("degree D: F =", F[D], "F/U =", actual[D], "predicted F/U =", predicted[D])
    print("degree-D Mobius histogram:", sorted(Counter(s for u, s in top).items()))
    print("triple lcm: dividing generators =", sum((g & triple) == g for g in gens),
          "Mobius =", mu.get(triple, 0))
    print("audit rows are (tuple of (row,size,multiplicity), Mobius); count =", len(audit),
          "SHA256 of repr =", sha256(repr(audit).encode("ascii")).hexdigest())
    if len(audit) <= 24:
        print(audit)
    return audit

audits = {t: test(t) for t in (3, 4)}
```
