```python
from math import comb, factorial
from fractions import Fraction

N = 184
U = [[1] + [0] * N, [1] * (N + 1)]
weight, square = [], []
for s in range(N + 1):
    b = [comb(s, i) for i in range(s + 1)]
    square.append([v * v for v in b])
    weight.append([v * (v - (b[i - 1] if i else 0)) for i, v in enumerate(b)])

# Multiply the Toda identity by F_{j-1}, then extract (s!)^2 [z^s].
# The two numerator terms have weights C(s,i)^2 and C(s,i)C(s,i-1).
for j in range(1, 23):
    prev, cur = U[j - 1], U[j]
    nxt = []
    for s in range(len(cur) - 1):
        rhs = sum(w * cur[i] * cur[s + 1 - i] for i, w in enumerate(weight[s]))
        known = sum(square[s][i] * prev[i] * nxt[s - i] for i in range(1, s + 1))
        nxt.append(rhs - known)
    U.append(nxt)

P = [[0] + [U[j][s] - U[j - 1][s] for j in range(1, 24)] for s in range(162)]
for s in range(1, 162):
    assert P[s][1] == 1 and P[s][2] == comb(2 * s, s) // (s + 1) - 1
    assert all(v >= 0 for v in P[s])
    if s <= 23:
        assert sum(P[s]) == factorial(s) and P[s][s] == 1 and not any(P[s][s+1:])
assert P[18][1:19] == [
    1, 477638699, 2981386305018, 207591285198178, 1429401763567226,
    2426299018270338, 1631788075873114, 568209449266202, 118504614869214,
    16029615164446, 1470147102730, 93574631242, 4166173834, 128922442,
    2708305, 36721, 289, 1
]

def evaluate(n, k):
    d = 2 * k
    terms = [P[n-1][i] * P[n+1][d-i] - P[n][i] * P[n][d-i] for i in range(1, d)]
    return terms[k-1], sum(terms)

assert evaluate(4, 2) == (-5, 39)
ranked, failures, all_values = [], [], []
for k in range(2, 13):
    local = []
    for n in range(18, 161):
        B, D = evaluate(n, k)
        all_values.append((D, n, k))
        if D < 0:
            failures.append((n, k, D))
        if B < 0:
            A, R = -B, D - B
            local.append((Fraction(R, A), n, k, A, R, D))
    ranked.extend(local)
    if local:
        q, n, *_ = min(local)
        print(f"k={k}: {len(local)} negative balanced terms; n range "
              f"{local[0][1]}..{local[-1][1]}; least R/A at n={n}, approx {float(q):.9g}")
    else:
        print(f"k={k}: no negative balanced terms")

print("full coefficients (negative, zero, positive):",
      len(failures), sum(D == 0 for D, _, _ in all_values), sum(D > 0 for D, _, _ in all_values))
print("smallest full coefficient (D,n,k):", min(all_values))
print("negative balanced terms:", len(ranked))
for q, n, k, A, R, D in sorted(ranked)[:3]:
    print(f"closest: n={n} d={2*k} A={A} R={R} D={D} R/A={q}")
if failures:
    print("first negative certificate (n,k,D):", min(failures))
```
