```python
from collections import Counter
from itertools import product, combinations_with_replacement

def branching(n, word):
    lam = tuple(range(2*n - 2, -1, -2))
    d = (0, 2) + tuple(word[i % len(word)] for i in range(n - 3)) + (2, 0)
    alpha = tuple(lam[i] + d[i] - d[i+1] for i in range(n))
    target = [0]
    for a in alpha:
        target.append(target[-1] + a)

    # Descend the Hall-Littlewood branching graph. Each row has its
    # prescribed size; coefficients are lists of signed Python integers.
    rows = {lam: [1]}
    for j in range(n, 1, -1):
        next_rows = {}
        for upper, P in rows.items():
            head = upper[:-1]
            loss = sum(head) - target[j-1]
            if loss < 0:
                continue
            assert loss <= d[j-1] <= 3
            um = Counter(upper)
            for changed in combinations_with_replacement(range(j-1), loss):
                v = list(head)
                for i in changed:
                    v[i] -= 1
                if any(v[i] < upper[i+1] for i in changed):
                    continue
                lower = tuple(v)
                Q = P
                if changed:
                    lm = Counter(lower)
                    for a, m in lm.items():
                        if a > 0 and m > um[a]:
                            # psi_{upper/lower} at -t has factor 1-(-t)^m.
                            assert m == um[a] + 1 and m <= 2
                            R = Q + [0]*m
                            sign = 1 if m % 2 else -1
                            for k, c in enumerate(Q):
                                R[k+m] += sign*c
                            Q = R
                if lower not in next_rows:
                    next_rows[lower] = Q.copy()
                else:
                    R = next_rows[lower]
                    if len(R) < len(Q):
                        R.extend([0]*(len(Q)-len(R)))
                    for k, c in enumerate(Q):
                        R[k] += c
        rows = next_rows
    assert set(rows) == {(alpha[0],)}
    P = rows[(alpha[0],)]
    while P and not P[-1]:
        P.pop()
    return P

seen = {}
for length in range(1, 5):
    for w in product((2, 3), repeat=length):
        profile = tuple(w[i % length] for i in range(5))
        if profile not in seen:
            seen[profile] = branching(8, w)
print("independent branching n=8: profiles, slots, nonpositive:",
      len(seen), sum(map(len, seen.values())),
      sum(c <= 0 for P in seen.values() for c in P))
for w in ((2,), (2,3), (3,)):
    print("n=8", w, seen[tuple(w[i % len(w)] for i in range(5))])

P = branching(64, (2,))
print("independent branching n=64 all 2: degree, constant, penultimate, leading, nonpositive:",
      len(P)-1, P[0], P[-2], P[-1], sum(c <= 0 for c in P))
```
