```python
from itertools import combinations
from math import comb

k = 6
path = tuple(range(k))
chords = set(combinations(path, 2)) - set(zip(path, path[1:]))
chord_degrees = [sum(v in edge for edge in chords) for v in path]
a6 = 3 * 2 ** (k // 2 - 1) - 2
print("Path chords:", len(chords), "degrees:", chord_degrees)

for m in (10, 11):
    o, d = m - k, m - 4
    sat_path = m - m // a6  # Theorem 2.1(iv)
    required = comb(m, 2) - sat_path + 1
    cap = o * d + len(chords) + 1

    # For outsiders B: D = e(F[copy]) + sum(deg_F(b) for b in B) - e(F[B]).
    budgets = []
    for inside in range(1, len(chords) + 2):
        for e_B in range(comb(o, 2) + 1):
            for degree_shortfall in range(o * d + 1):
                D = inside + o * d - degree_shortfall - e_B
                if D >= required:
                    budgets.append((D, inside, e_B, degree_shortfall))
    print(f"m={m}: sat(P6)={sat_path}, required D={required}, repair cap={cap}")
    print("Surviving (D, inside, outsider edges, outsider degree shortfall):", budgets)
    assert budgets == ([] if m == 10 else [(46, 11, 0, 0)])

# At m=11 equality applies to both repairs. Each new outsider has degree 7.
# A first-copy center has at most five outside neighbors plus the repaired edge.
o, d = 5, 7
assert o + 1 < d
B = tuple(range(o))
b = B[0]
print("p | chord-independent newcomer sets | exchanges | pass b | pass all")
for p in range(1, o + 1):
    newcomers = [S for S in combinations(path, p)
                 if chords.isdisjoint(combinations(S, 2))]
    exchanges = pass_b = pass_all = 0
    for leaving in combinations(B, p):
        if b not in leaving:
            continue
        for _ in newcomers:
            exchanges += 1
            # The second repair is incident with b and cannot hit another
            # vertex of independent B. Each leaver can see only the p newcomers
            # outside the second copy, and at most four chord neighbors inside.
            capacity = p + max(chord_degrees)
            pass_b += d - 1 <= capacity
            pass_all += all(d - int(v == b) <= capacity for v in leaving)
    print(p, len(newcomers), exchanges, pass_b, pass_all, sep=" | ")
    assert pass_all == 0
```
