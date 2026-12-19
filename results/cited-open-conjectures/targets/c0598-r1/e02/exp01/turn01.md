```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

V = list(combinations(range(1, 6), 2))
H = [sum(1 << j for j, b in enumerate(V) if set(a).isdisjoint(b)) for a in V]
ALL = (1 << 10) - 1
X, VTX = 10, 11

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def subsets(n, k):
    return [(s, sum(1 << i for i in s)) for s in combinations(range(n), k)]

def induces_path(A, s, m):
    deg = [(A[i] & m).bit_count() for i in s]
    if deg.count(1) != 2 or deg.count(2) != len(s) - 2:
        return False
    # The degree sequence alone does not exclude a disjoint cycle.
    front = 1 << s[deg.index(1)]
    seen = front
    while front:
        nxt = 0
        for i in bits(front):
            nxt |= A[i]
        front = nxt & m & ~seen
        seen |= front
    return seen == m

HC = [h | (1 << i) for i, h in enumerate(H)]
expand = [0] * (ALL + 1)
for m in range(1, ALL + 1):
    b = m & -m
    expand[m] = expand[m ^ b] | HC[b.bit_length() - 1]

def two_cops(A):
    # Cops use A; robber starts and remains among vertices 0,...,9.
    closed = [adj | (1 << i) for i, adj in enumerate(A)]
    pairs = list(combinations_with_replacement(range(len(A)), 2))
    index = {p: i for i, p in enumerate(pairs)}
    moves = [set(index[min(a, b), max(a, b)]
                 for a in bits(closed[i]) for b in bits(closed[j]))
             for i, j in pairs]
    rows = [ALL & ~(closed[i] | closed[j]) for i, j in pairs]
    trace = []
    first_win = None
    t = 1
    while True:
        trace.append((sum(r.bit_count() for r in rows), sum(bool(r) for r in rows)))
        if first_win is None and 0 in rows:
            first_win = (t, pairs[rows.index(0)])
        replies = [expand[r] for r in rows]
        new = []
        for r, destinations in zip(rows, moves):
            for d in destinations:
                r &= replies[d]
                if not r:
                    break
            new.append(r)
        if new == rows:
            return first_win, trace, Counter(r.bit_count() for r in rows)
        rows = new
        t += 1

print("labels (0-based):", V, "x=10, v=11")
print("H induced P5 and P6 subset counts:",
      [sum(induces_path(H, s, m) for s, m in subsets(10, k)) for k in (5, 6)])
print("H two cops: (first winning horizon and pair, trace (states,nonempty pairs),"
      " fixed-point row-size histogram):", two_cops(H))
print("H dominating triple:", next(p for p in combinations(range(10), 3)
                                    if (HC[p[0]] | HC[p[1]] | HC[p[2]]) == ALL))

six = subsets(12, 6)
rejected = Counter()
free = {}
for mask in range(1, ALL + 1):
    A = [h | (((mask >> i) & 1) << X) for i, h in enumerate(H)] + [mask]
    G = A[:X] + [mask | (1 << VTX), 1 << X]
    if any(induces_path(G, s, m) for s, m in six):
        rejected[mask.bit_count()] += 1
    else:
        free[mask] = two_cops(A)

perms = [[V.index(tuple(sorted((p[a-1], p[b-1])))) for a, b in V]
         for p in permutations(range(1, 6))]
survivors = sorted(m for m, (win, _, _) in free.items() if win is None)
print("masks total / P6-rejected / P6-free / two-cop-loss:",
      ALL, sum(rejected.values()), len(free), len(survivors))
print("degree : rejected, P6-free, two-cop-loss")
for d in range(1, 11):
    print(d, rejected[d], sum(m.bit_count() == d for m in free),
          sum(m.bit_count() == d for m in survivors))
print("optimal capture horizon histogram (None = loss):",
      Counter(win[0] if win else None for win, _, _ in free.values()))
print("P6-free orbits: rep, multiplicity, optimal (turns,pair), fixed-point (states,nonempty pairs)")
unseen = set(free)
while unseen:
    m = min(unseen)
    orb = {sum(1 << p[i] for i in bits(m)) for p in perms}
    assert orb <= unseen
    win, trace, _ = free[m]
    assert all(free[q][1] == trace for q in orb)
    print(hex(m), len(orb), win, trace[-1])
    unseen -= orb
print("surviving labeled masks:", [hex(m) for m in survivors])
```
