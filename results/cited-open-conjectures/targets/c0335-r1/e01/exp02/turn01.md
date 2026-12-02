```python
from collections import Counter
from math import isqrt

S = 10**8  # Every printed interval [L,U] denotes [L/S,U/S].

def tree(a, j, b, c):
    n = 3*a + 2
    d = [4]*(a-j) + [3]*b + [2]*c
    d += [1]*(n-len(d))
    assert len(d) == n and d[0] == 4 and sum(d) == 2*(n-1)
    p = [-1]
    for v, degree in enumerate(d):
        assert v < len(p)
        p.extend([v]*(degree - int(v != 0)))
    assert len(p) == n
    return p

def subtree(p, x):
    s = x.copy()
    for v in range(len(p)-1, 0, -1):
        s[p[v]] += s[v]
    return s

def distance_product(p, x):
    s = subtree(p, x)
    # Each edge contributes its descendant weight to the root's distance sum.
    y = [sum(s[1:])] + [0]*(len(p)-1)
    for v in range(1, len(p)):
        y[v] = y[p[v]] + s[0] - 2*s[v]
    return y

def perron(p):
    x = [1]*len(p)
    for k in range(151):
        y = distance_product(p, x)
        lo = min(S*t//u for t, u in zip(y, x))
        hi = max((S*t+u-1)//u for t, u in zip(y, x))
        if hi-lo <= 2:
            return lo, hi, k  # Collatz-Wielandt witness x = D^k 1
        x = y
    raise ArithmeticError("Perron interval did not converge")

counts = {j: Counter() for j in range(1, 5)}
records = {j: [] for j in counts}
winners, unresolved = [], []
for a in range(6, 27):
    n = 3*a+2
    C = perron(tree(a, 0, 0, 0))
    for j in counts:
        for b in range(3*j//2+1):
            c = 3*j-2*b
            key = (a, j, b, c)
            p = tree(*key)
            s = subtree(p, [1]*n)
            twice_W = 2*sum(t*(n-t) for t in s[1:])
            T = None
            if S*twice_W > n*C[1]:
                result = "mean rejects"
                lower = S*twice_W//n
            else:
                r = distance_product(p, [1]*n)
                assert sum(r) == twice_W
                ss = sum(t*t for t in r)
                if S*S*ss > n*C[1]**2:
                    result = "second moment rejects"
                    lower = isqrt(S*S*ss//n)
                else:
                    T = perron(p)
                    lower = T[0]
                    if T[0] > C[1]:
                        result = "Perron rejects"
                    elif T[1] < C[0]:
                        result = "counterexample"
                        winners.append((key, T, C))
                    else:
                        result = "unresolved"
                        unresolved.append((key, T, C))
            counts[j][result] += 1
            records[j].append((lower-C[1], key, p, C, T))

assert sum(sum(h.values()) for h in counts.values()) == 378
print("Interval denominator:", S, "; radius triples are (L,U,power k).")
print("Counts:", {j: dict(h) for j, h in counts.items()})
print("Counterexamples (tuple, candidate, complete):", winners)
print("Overlapping certificates:", unresolved)

# Rank the smallest gap for each j, without mistaking a filter bound for a radius.
for j, rows in records.items():
    best_hi = None
    ranked = []
    for lower_gap, key, p, C, T in sorted(rows, key=lambda row: row[0]):
        if best_hi is not None and lower_gap > best_hi:
            break
        if T is None:
            T = perron(p)
        gl, gu = T[0]-C[1], T[1]-C[0]
        ranked.append((gl, gu, key, T, C))
        best_hi = gu if best_hi is None else min(best_hi, gu)
    print("j =", j, "closest (gap L, gap U, tuple, candidate, complete):",
          [row for row in ranked if row[0] <= best_hi])
```
