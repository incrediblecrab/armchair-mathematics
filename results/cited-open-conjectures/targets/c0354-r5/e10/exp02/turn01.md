```python
from itertools import product, combinations_with_replacement
from math import comb
from time import monotonic

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def search(m, swap, seconds=65):
    start = monotonic()
    n = 2*m + 3

    def image(t):
        a, w, b = t
        v = 7 ^ w
        if swap:
            v = (v & 4) | ((v & 1) << 1) | ((v & 2) >> 1)
        return m-b, v, m-a

    def minima(t, u):
        a, w, b = t
        c, v, d = u
        return (max(0, a+c-m) + (w & v).bit_count() + max(0, b+d-m),
                max(0, m-a-c) + (7 ^ (w | v)).bit_count() + max(0, m-b-d))

    O = []
    for t in product(range(m+1), range(8), range(m+1)):
        u = image(t)
        assert image(u) == t and u != t
        if t < u and all(min(minima(x, y)) >= 2
                         for x, y in combinations_with_replacement((t, u), 2)):
            O.append((t, u))
    N = len(O)
    D = [0]*N
    for i in range(N):
        for j in range(i):
            if any(min(minima(x, y)) < 2 for x in O[i] for y in O[j]):
                D[i] |= 1 << j
                D[j] |= 1 << i
    ow = [sum(comb(m, a)*comb(m, b) for a, w, b in orb) for orb in O]

    # Equal open conflict neighborhoods are mutually compatible;
    # all members of such a class may be taken together.
    twins = {}
    for i, d in enumerate(D):
        twins.setdefault(d, []).append(i)
    groups = sorted(twins.values(),
                    key=lambda g: (-sum(ow[i] for i in g), -D[g[0]].bit_count(), g[0]))
    h = len(groups)
    C = [sum(1 << j for j, g in enumerate(groups) if D[f[0]] >> g[0] & 1)
         for f in groups]
    W = [sum(ow[i] for i in g) for g in groups]
    full = (1 << h) - 1
    best, sol, nodes = 0, 0, 0

    def save(s, mask):
        nonlocal best, sol
        if s > best:
            best, sol = s, mask

    for rule in range(4):
        P, mask, s = full, 0, 0
        while P:
            def key(i):
                q = C[i] & P
                if rule == 0: return W[i]
                if rule == 1: return W[i]**2 // (1 + q.bit_count())
                if rule == 2: return (W[i]*100000) // (1 + sum(W[j] for j in bits(q)))
                return -q.bit_count()
            i = max(bits(P), key=key)
            mask |= 1 << i
            s += W[i]
            P &= ~(C[i] | (1 << i))
        save(s, mask)

    def visit(P, chosen, score):
        nonlocal nodes
        nodes += 1
        if nodes % 512 == 0 and monotonic()-start > seconds:
            raise TimeoutError
        for i in bits(P):
            if not (C[i] & P):
                P ^= 1 << i
                chosen |= 1 << i
                score += W[i]
        save(score, chosen)
        if not P:
            return

        # Charge integer layers of conflict cliques up to best-score.
        # An improving solution must contain a vertex with residual weight.
        budget, active, rem = best-score, P, W.copy()
        while active:
            q, clique = active, []
            while q:
                i = (q & -q).bit_length()-1
                clique.append(i)
                q &= C[i]
            cost = min(rem[i] for i in clique)
            if cost > budget:
                break
            budget -= cost
            for i in clique:
                rem[i] -= cost
                if rem[i] == 0:
                    active ^= 1 << i
        for i in bits(active):
            P ^= 1 << i
            visit(P & ~C[i], chosen | (1 << i), score + W[i])

    exact = True
    try:
        visit(full, 0, 0)
    except TimeoutError:
        exact = False

    chosen_orbits = [j for i in bits(sol) for j in groups[i]]
    types = [t for j in chosen_orbits for t in O[j]]
    checks = list(minima(x, y) for x, y in combinations_with_replacement(types, 2))
    min_i, min_o = map(min, zip(*checks))
    assert min(min_i, min_o) >= 2 and sum(ow[j] for j in chosen_orbits) == best
    def K(k):
        a = k - k%2
        return (1 << (k-a))*sum(comb(a,j) for j in range(a//2))
    benchmark = max(K(k)*K(n-k) for k in range(2, n-1))
    # Each row (a,b,maskbyte) lists canonical (a,w,b) with bit w set.
    rows = {}
    for j in chosen_orbits:
        a, w, b = O[j][0]
        rows[a,b] = rows.get((a,b),0) | (1 << w)
    print(dict(n=n, pi="(01)" if swap else "id", feasible_orbits=N,
               twin_classes=h, exact=exact, weight=best, product=benchmark,
               min_intersection=min_i, min_omissions=min_o,
               chosen_orbits=len(chosen_orbits), nodes=nodes,
               rows=[(a,b,f"{v:02x}") for (a,b),v in sorted(rows.items())]),
          flush=True)

for m, swap in product((6, 8), (False, True)):
    search(m, swap)
```
