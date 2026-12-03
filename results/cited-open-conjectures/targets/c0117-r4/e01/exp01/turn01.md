```python
from math import comb, factorial

# Store (s!)^2 [y^s] B_j as integers. Products then use binom(s,i)^2.
N = 184
square = []
rhs_weight = []
for s in range(N + 1):
    c = [comb(s, i) for i in range(s + 1)]
    square.append([v*v for v in c])
    rhs_weight.append([v*(v - (c[i-1] if i else 0)) for i, v in enumerate(c)])

cap = [[1] + [0]*N, [1]*(N+1)]
for j in range(1, 23):
    prev, a = cap[-2:]
    q = []
    for s in range(len(a)-1):
        # B'_j + y B''_j shifts the scaled sequence by one.
        # For y(B'_j)^2 the weight is binom(s,i) binom(s,i-1).
        rhs = sum(w*a[i]*a[s+1-i] for i, w in enumerate(rhs_weight[s]))
        q.append(rhs - sum(square[s][i]*prev[i]*q[s-i] for i in range(1, s+1)))
    cap.append(q)

assert all(v == comb(2*s, s)//(s+1) for s, v in enumerate(cap[2]))
P = [[0] + [cap[i][s] - cap[i-1][s] for i in range(1, 24)] for s in range(162)]
assert all(min(row) >= 0 for row in P)
assert all(sum(P[s]) == factorial(s) for s in range(1, 24))

def products(m, n, k):
    t = 2*k
    left = sum(P[m-1][i]*P[n+1][t-i] for i in range(1, t))
    right = sum(P[m][i]*P[n][t-i] for i in range(1, t))
    equal = P[m-1][k]*P[n+1][k] - P[m][k]*P[n][k]
    return left, right, equal

assert products(5, 5, 3) == (5938, 5035, -292)
negative_equal = {k: [] for k in range(3, 13)}
failures = []
zeros = total = 0
smallest = closest = worst_compensation = None

for n in range(18, 161):
    for m in range(n-8, n+1):
        for k in range(3, 13):
            coord = (m, n, 2*k)
            left, right, equal = products(m, n, k)
            d = left - right
            total += 1
            zeros += d == 0
            if d < 0:
                failures.append((coord, left, right))
            if smallest is None or d < smallest[0]:
                smallest = (d, coord, left, right)
            if closest is None or d*closest[1] < closest[0]*right:
                closest = (d, right, coord)
            if equal < 0:
                magnitude, rest = -equal, d-equal
                negative_equal[k].append((coord, magnitude, rest))
                if (worst_compensation is None or
                        rest*worst_compensation[1] < worst_compensation[0]*magnitude):
                    worst_compensation = (rest, magnitude, coord, left, right)

print("full coefficients: total, positive, zero, negative =",
      total, total-zeros-len(failures), zeros, len(failures))
print("smallest full difference (difference, (m,n,t), left, right):", smallest)
d, right, coord = closest
print("smallest relative margin (coord, floor(10^9 * difference/right)):",
      coord, 10**9*d//right)
print("k | negative equal splits | first and last n with a negative equal split")
for k, records in negative_equal.items():
    ns = [coord[1] for coord, mag, rest in records]
    print(k, len(records), (min(ns), max(ns)) if ns else "-")
if worst_compensation is not None:
    rest, mag, coord, left, right = worst_compensation
    print("least compensation ratio: (m,n,t) =", coord)
    print("equal split =", -mag, "remaining splits =", rest)
    print("floor(10^6 * remaining/abs(equal)) =", 10**6*rest//mag)
    print("two product coefficients =", left, right)
if failures:
    print("first counterexample ((m,n,t), left, right):", failures[0])
```
