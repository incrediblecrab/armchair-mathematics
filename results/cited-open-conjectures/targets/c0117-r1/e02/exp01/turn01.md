```python
from math import comb, factorial, isqrt
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left

N, K = 257, 79
L = N + K - 1
fac = [factorial(s) for s in range(L + 1)]
sq, gap = [], []
for s in range(L + 1):
    b = [comb(s, i) for i in range(s + 1)]
    sq.append([v*v for v in b])
    gap.append([(b[i+1] - b[i])**2 for i in range(s//2)])

# F_k(t) = sum_s u_k(s) t^s/(s!)^2, t = xy. For the Toeplitz
# determinant with symbol exp(x*z + y/z), differentiating shifts
# one boundary row/column. Desnanot-Jacobi therefore gives
# F_{k+1} F_{k-1} = F_k (t F_k')' - t (F_k')^2.
# Pairing terms i and s-1-i on the right gives the squared gaps above.
U = [[1] + [0]*L, [1]*(L+1)]
for k in range(1, K):
    prev, cur = U[-2:]
    nxt = []
    for s in range(len(cur)-1):
        rhs = cur[s+1] + sum(w*cur[i+1]*cur[s-i]
                             for i, w in enumerate(gap[s]))
        v = rhs - sum(sq[s][i]*prev[i]*nxt[s-i] for i in range(1, s+1))
        assert cur[s] <= v <= fac[s]
        if s <= k+1:
            assert v == fac[s]
        nxt.append(v)
    U.append(nxt)

assert len(U[K]) == N+1
assert all(U[2][s] == comb(2*s, s)//(s+1) for s in range(N+1))
P = [[0] + [U[k][s]-U[k-1][s] for k in range(1, min(K, s)+1)]
     for s in range(N+1)]
for s in range(1, 9):
    direct = [0]*(s+1)
    for p in permutations(range(s)):
        tails = []
        for v in p:
            i = bisect_left(tails, v)
            if i == len(tails):
                tails.append(v)
            else:
                tails[i] = v
        direct[len(tails)] += 1
    assert P[s] == direct

def product(a, b, d):
    A, B = P[a], P[b]
    return sum(A[i]*B[d-i] for i in range(max(1, d-len(B)+1), min(d, len(A))))

def better(new, old):
    return old is None or new[0]*old[1] < old[0]*new[1]

counts = [[0, 0, 0] for _ in range(5)]  # positive, zero, negative
mins = [None]*5
first_negative = None
for n in range(18, 257):
    for j in range(5):
        m = n-j
        row = []
        for d in range(3, min(m+n-1, isqrt(16*n)+16)+1):
            a, b = product(m-1, n+1, d), product(m, n, d)
            assert b > 0
            c = (a, b, (m, n, d))
            counts[j][0 if a>b else 1 if a==b else 2] += 1
            if a < b and first_negative is None:
                first_negative = c
            if better(c, mins[j]):
                mins[j] = c
            row.append(c)
        if j == 0 and n in (32, 64, 128, 256):
            peak = max(range(len(row)), key=lambda i: row[i][1])
            shoulder = min(row[peak+1:peak+7], key=lambda c: Fraction(c[0], c[1]))
            print("diagonal n, product mode, upper-shoulder minimum degree and ratio:",
                  n, row[peak][2][2], shoulder[2][2], shoulder[0]/shoulder[1])

best = min(mins, key=lambda c: Fraction(c[0], c[1]))
print("positive/zero/negative by offset:", counts)
print("total tested:", sum(map(sum, counts)))
for j, (a, b, loc) in enumerate(mins):
    print("offset, minimum location, ratio approximation:", j, loc, a/b)
a, b, loc = best
print("global minimum (m,n,d):", loc)
print("exact reduced product ratio:", Fraction(a, b))
print("first negative (left product coefficient, right product coefficient, location):",
      first_negative)
```
