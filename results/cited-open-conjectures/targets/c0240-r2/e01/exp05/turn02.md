```python
from collections import Counter
from itertools import combinations_with_replacement

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def solve(q, L, a):
    n = q*q + q + 1
    full = (1 << n) - 1

    def rot(m, s):
        return ((m << s) | (m >> (n - s))) & full

    line = sum(1 << x for x in L)
    C = line | rot(line, a)
    B = full ^ C
    canonical = 1 << C.bit_count()

    # Independent enumeration: include singleton witnesses too.
    W = {}
    for s in range(n):
        t = rot(C, s)
        h = t
        while True:
            W[h] = W.get(h, 0) | (1 << s)
            if not h:
                break
            h = (h - 1) & t

    counts = Counter(W.values())
    assert all(sum(w for m, w in counts.items() if m & (1 << s))
               == canonical for s in range(n))
    M = sorted((m for m in counts if m.bit_count() >= 2),
               key=lambda m: (-counts[m], -m.bit_count(), m))
    w = [counts[m] for m in M]
    k = len(M)
    adj = [sum(1 << j for j, t in enumerate(M) if i != j and m & t)
           for i, m in enumerate(M)]
    by_size = sorted(range(k), key=lambda i: (-M[i].bit_count(), -w[i], M[i]))

    bestQ = tuple(i for i, m in enumerate(M) if m & 1)
    best = star = sum(w[i] for i in bestQ)
    nodes = 0

    def record(score, Q):
        nonlocal best, bestQ
        if score > best:
            best, bestQ = score, Q

    def search(P, score, Q):
        nonlocal nodes
        nodes += 1
        ids = list(indices(P))
        if score + sum(w[i] for i in ids) <= best:
            return

        # Positive-weight vertices compatible with everyone can all be taken.
        forced = tuple(i for i in ids if not (P & ~(adj[i] | (1 << i))))
        if forced:
            P ^= sum(1 << i for i in forced)
            Q += forced
            score += sum(w[i] for i in forced)
            record(score, Q)
            if not P:
                return
            ids = list(indices(P))

        # In each color class the witness masks are pairwise disjoint.
        chosen_bound = None
        for order in (ids, (i for i in by_size if P & (1 << i))):
            unions, classes, maxima = [], [], []
            for i in order:
                for j, u in enumerate(unions):
                    if not (M[i] & u):
                        unions[j] |= M[i]
                        classes[j] |= 1 << i
                        maxima[j] = max(maxima[j], w[i])
                        break
                else:
                    unions.append(M[i])
                    classes.append(1 << i)
                    maxima.append(w[i])
            bound = sum(maxima)
            if score + bound <= best:
                return
            if chosen_bound is None or bound < chosen_bound:
                chosen_bound, blocks, caps = bound, classes, maxima

        # Exhaust branches taking one vertex from the last occupied class.
        remaining = chosen_bound
        for block, cap in zip(reversed(blocks), reversed(caps)):
            if score + remaining <= best:
                break
            P ^= block
            for i in indices(block):
                record(score + w[i], Q + (i,))
                search(P & adj[i], score + w[i], Q + (i,))
            remaining -= cap

    for i, m in enumerate(M):
        if m != min(rot(m, s) for s in range(n)):
            continue
        # Every nonempty clique has a smallest mask, rotatable to such a seed.
        P = adj[i] & sum(1 << j for j, t in enumerate(M)
                         if t.bit_count() >= m.bit_count())
        greedy, available = (i,), P
        while available:
            j = (available & -available).bit_length() - 1
            greedy += (j,)
            available &= adj[j]
        record(sum(w[j] for j in greedy), greedy)
        search(P, w[i], (i,))

    selected = {M[i] for i in bestQ}
    F = [full ^ h for h, m in W.items() if m in selected]
    translates = [rot(B, s) for s in range(n)]
    assert len(F) == best
    assert all(any(t & ~(x & y) == 0 for t in translates)
               for x, y in combinations_with_replacement(F, 2))
    print("q,a =", (q, a), "B =", list(indices(B)),
          "multi-star =", star, "exact multi optimum =", best,
          "canonical =", canonical, "exact full optimum =", max(best, canonical),
          "search nodes =", nodes, flush=True)
    if best == star:
        print("Optimal multi-clique: all realized multi-witness masks containing shift 0.",
              flush=True)
    else:
        minimal = sorted(m for m in selected
                         if not any(t != m and (m & t) == t for t in selected))
        assert selected == {m for m in M if any((m & t) == t for t in minimal)}
        print("Optimal multi-clique: all realized masks containing one of", minimal,
              flush=True)

for q, L, shifts in [(3, (0, 1, 3, 9), (1, 2)),
                     (4, (0, 1, 4, 14, 16), (1, 3, 7))]:
    for a in shifts:
        solve(q, L, a)
```
