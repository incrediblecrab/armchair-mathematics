```python
from math import comb, factorial
from collections import Counter

R, K = 161, 22
L = R + K - 1
C = [[comb(r, i) for i in range(r + 1)] for r in range(L + 1)]
W = [[v*v for v in row] for row in C]
V = [[v*(v - (row[i-1] if i else 0)) for i, v in enumerate(row)] for row in C]

# F_k(u) = sum U[k][r] u^r/(r!)^2, u=xy. In the two-variable
# Gessel determinant, d/dx shifts a row and d/dy shifts a column.
# Desnanot-Jacobi gives F_{k+1}F_{k-1}
# = F_k(F'_k + u F''_k) - u(F'_k)^2.
U = [[1] + [0]*L, [1]*(L+1)]
for k in range(1, K):
    prev, cur = U[k-1], U[k]
    out = []
    for r in range(len(cur)-1):
        rhs = sum(v*cur[i]*cur[r+1-i] for i, v in enumerate(V[r]))
        rhs -= sum(W[r][i]*prev[i]*out[r-i] for i in range(1, r+1))
        out.append(rhs)
    U.append(out)

p = [[0] + [U[k][r]-U[k-1][r] for k in range(1, K+1)] for r in range(R+1)]
assert all(U[2][r] == comb(2*r, r)//(r+1) for r in range(R+1))
assert all(sum(p[r]) == factorial(r) for r in range(1, K+1))
assert all(min(row) >= 0 for row in p)
assert p[8][1:9] == [1,1429,14337,17557,6105,841,49,1]

def sign(x):
    return (x > 0) - (x < 0)

# Records are (D, B, a, m, n). Rank ratios by exact cross multiplication.
def cmp(x, y):
    return sign(x[0]*y[1] - y[0]*x[1])

def smaller(x, y):
    return x if y is None or cmp(x, y) < 0 else y

def describe(x):
    if x is None:
        return None
    d, B, a, m, n = x
    return dict(a=a, m=m, n=n, t=2*a+3, floor_1e12_D_over_B=10**12*d//B)

stats = Counter()
best = best_sw = best_pair = neg = None
for a in range(4, 11):
    b, t = a+3, 2*a+3
    switches = []
    width_best = None
    for m in range(60, 97):
        ns = list(range(m+9, 161))
        rows, order, dominant = {}, {}, {}
        found = []
        last = None
        for n in ns:
            terms = [p[m][i]*p[n][t-i] for i in range(1, t)]
            B = sum(terms)
            A = sum(p[m-1][i]*p[n+1][t-i] for i in range(1, t))
            rec = (A-B, B, a, m, n)
            rows[n] = rec
            best = smaller(rec, best)
            stats["D sign", sign(A-B)] += 1
            if A < B and neg is None:
                neg = (m,n,t,A,B)
            X, Y = terms[a-1], terms[a]
            order[n] = sign(X-Y)
            dominant[n] = min(X,Y) > max(terms[:a-1] + terms[a+1:])
            if not order[n]:
                stats["split ties"] += 1
            elif last is not None and order[last] != order[n]:
                found.append((last,n))
            if order[n]:
                last = n
            if n > ns[0]:
                stats["all ratio steps", cmp(rec, rows[n-1])] += 1
        switches.append([right for left,right in found])
        for left,right in found:
            stats["switch direction",order[left],order[right]] += 1
            stats["switch gap",right-left] += 1
            good = dominant[left] and dominant[right]
            stats["strict top two both sides",good] += 1
            if good:
                lrec, rrec = rows[left], rows[right]
                low = smaller(lrec, rrec)
                width_best = smaller(low, width_best)
                if best_sw is None or cmp(low, best_sw) < 0:
                    best_sw, best_pair = low, (lrec, rrec)
                stats["switch ratio step",cmp(rrec,lrec)] += 1
                for n in (left,right):
                    if n-1 in rows and n+1 in rows:
                        dip = cmp(rows[n],rows[n-1]) < 0 and cmp(rows[n],rows[n+1]) < 0
                        stats["switch endpoint strict local dip",dip] += 1
                    else:
                        stats["switch endpoint at scan edge"] += 1
    print("a =", a, "first n after reversal(s), in m=60..96 order:",
          [v[0] if len(v)==1 else v for v in switches])
    print("  minimum verified switch-endpoint margin:", describe(width_best))

print("counts:", dict(stats))
print("whole-scan minimum:", describe(best))
print("least-margin verified switch, both sides:",
      [describe(r) for r in best_pair] if best_pair else None)
if best_sw:
    d, B, a, m, n = best_sw
    print("least-margin switch endpoint exact (m,n,t,A,B):", (m,n,2*a+3,B+d,B))
print("first negative (m,n,t,A,B):", neg)
```
