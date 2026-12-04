```python
from itertools import combinations

q = 37
shifts = range(1, 19)  # c and -c give the same agreement count
multipliers = set(range(1, q))
punctures = {d + b for d in (1, 2) for b in range(4)}

def report_cut(initial, allowed):
    final = initial.intersection(*allowed.values())
    cut = next(C for k in range(len(allowed) + 1)
               for C in combinations(allowed, k)
               if initial.intersection(*(allowed[c] for c in C)) == final)
    left = initial.copy()
    for c in cut:
        left &= allowed[c]
        print("  shift", c, "remaining", sorted(left))
    return final

for name, P in [
    ("x^5", [pow(x, 5, q) for x in range(q)]),
    ("(x^5+1)^5", [pow(pow(x, 5, q) + 1, 5, q) for x in range(q)]),
]:
    # m = 1/a, z = x+b, e = d+b. A root contributes an agreement
    # after splicing in infinity exactly when neither endpoint equals e.
    roots = {(c, m): [z for z in range(q)
                      if (P[(z+c) % q] - P[z] - m*c) % q == 0]
             for c in shifts for m in multipliers}
    print(name, "inverse multipliers permitting one agreement after at most two root deletions:")
    remaining = report_cut(multipliers, {
        c: {m for m in multipliers if 1 <= len(roots[c, m]) <= 3}
        for c in shifts
    })
    for m in sorted(remaining):
        print(" m =", m, "possible punctures after exact deletion:")
        report_cut(punctures, {
            c: {e for e in punctures
                if sum(z != e and (z+c) % q != e for z in roots[c, m]) == 1}
            for c in shifts
        })
    if name != "x^5":
        c = max(shifts, key=lambda c: len(roots[c, 36]))
        print(" m = -1: shift", c, "unpunctured roots", roots[c, 36])
```
