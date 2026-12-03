```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial

def endpoints(m, a, w, q):
    s = a + 2*m + 5 - q
    outer = tuple(s+w-i for i in range(1, a+1)) + tuple(range(2*m+4, 3, -2)) + (3, 2, 1)
    inner = tuple(s-i for i in range(1, a+1)) + tuple(range(2*m+1, 2, -2))
    assert all(x > y for p in (outer, inner) for x, y in zip(p, p[1:]))
    return outer, inner

def direct(k, p):
    la, mu = endpoints(*p)
    prev, prev_start = {(): 1}, 0
    for i, length in enumerate(la, 1):
        removed = mu[i-1] if i <= len(mu) else 0
        start = i + removed
        cur = {}
        for r in combinations_with_replacement(range(1, k+1), length-removed):
            cur[r] = sum(v for u, v in prev.items()
                         if all(u[c-prev_start] <= r[c-start]
                                for c in range(max(start, prev_start),
                                               min(start+len(r), prev_start+len(u)))))
        prev, prev_start = cur, start
    return sum(prev.values())

def zero(k):
    return [[0]*(k+2) for _ in range(k+2)]

def suffix(A, k):
    for i in range(k, 0, -1):
        total = 0
        for j in range(k, 0, -1):
            total += A[i][j]
            A[i][j] = total + A[i+1][j]
    return A

def cap(k):
    # T[b,c] counts the two rows below a cap row (a,b,c).
    T, U = zero(k), zero(k)
    for c in range(1, k+1):
        j = k-c+1
        for b in range(1, c+1):
            T[b][c] = (c-b+1)*comb(j+1, 2) + comb(j+1, 3)
            U[b][c] = (b+1)*T[b][c]
    suffix(T, k)
    suffix(U, k)
    D = zero(k)
    for s in range(1, k+1):
        for t in range(s, k+1):
            # Top cap row (u,v,s,t): sum over 1 <= u <= v <= s.
            D[s][t] = comb(s+1, 2)*U[s][t] - s*(s+1)*(2*s+1)//6*T[s][t]
    return suffix(D, k)

def extend(S, k):
    D = zero(k)
    for b in range(1, k+1):
        v = sum(S[a][b] for a in range(1, b+1))
        D[b][b:k+1] = [v]*(k-b+1)
    return suffix(D, k)

def det(rows):
    M = [r[:] for r in rows]
    n, sign, last = len(M), 1, 1
    for i in range(n-1):
        if not M[i][i]:
            j = next((j for j in range(i+1, n) if M[j][i]), None)
            if j is None:
                return 0
            M[i], M[j], sign = M[j], M[i], -sign
        pivot = M[i][i]
        for j in range(i+1, n):
            h = M[j][i]
            for l in range(i+1, n):
                M[j][l] = (M[j][l]*pivot-h*M[i][l])//last
        last = pivot
    return sign*M[-1][-1]

def join(S, k, a, w, q):
    # Transpose the rectangle and add i to zero-indexed row i.
    # A bottom bound y in its original column i becomes the row flag y+i.
    def row(i, y):
        return [comb(y+i+r-1, r) if r >= 0 else 0
                for r in range(a-i, a-i+w)]
    fixed = [row(i, k) for i in range(q, w)]
    first = [None] + [row(0, y) for y in range(1, k+1)]
    tail = [0]*w
    F = 0
    for b in range(k, 0, -1):
        tail = [v+x for v, x in zip(tail, row(q-1, b))]
        weights = [S[x][b] for x in range(1, b+1)]
        if q == 2:
            F += sum(weights)*det([first[b], tail] + fixed)
        else:
            head = [sum(v*first[x][j] for x, v in enumerate(weights, 1))
                    for j in range(w)]
            F += det([head, row(1, b), tail] + fixed)
    return F

def coefficients(values, d):
    diff, C = values[:], []
    while diff:
        C.append(diff[0])
        diff = [y-x for x, y in zip(diff, diff[1:])]
    assert C[d+1] == 0 and C[d] > 0
    L = sum((Fraction((-1)**(j-1)*C[j], j) for j in range(1, d+1)), Fraction())
    # Monomial coefficients with common denominator d!.
    scale = factorial(d)
    f, falling = [0]*(d+1), [1]
    for j in range(d+1):
        h = C[j]*(scale//factorial(j))
        for i, v in enumerate(falling):
            f[i] += h*v
        falling = [x-j*y for x, y in zip([0]+falling, falling+[0])]
    assert f[0] == 0 and Fraction(f[1], scale) == L and sum(f) == scale
    return L, sum(v > 0 for v in f[1:]), min(f[1:]) > 0

ms = (2, 3, 5, 8)
dims = ((2,5), (5,2), (3,3), (3,5), (5,3), (3,7), (7,3), (4,6), (6,4))
params = [(m,a,w,q) for m in ms for a,w in dims for q in (2,3) if q <= w]
seed = (3,2,5,2)
assert endpoints(*seed) == ((15,14,10,8,6,4,3,2,1), (10,9,7,5,3))
degree = {p: 3*p[0]+10+p[1]*p[2] for p in params}
vals = {p: [0] for p in params}
for k in range(1, max(degree.values())+2):
    S = cap(k)
    for m in range(1, max(ms)+1):
        if m in ms:
            for p in params:
                if p[0] == m and k <= degree[p]+1:
                    vals[p].append(join(S, k, *p[1:]))
        if m != max(ms):
            S = extend(S, k)

assert vals[seed][2] == 5804
checks = [(3,2,5,2), (3,2,5,3), (3,5,2,2), (3,3,5,3), (3,5,3,3)]
for p in checks:
    for k in (2,3,4):
        assert direct(k,p) == vals[p][k], (p,k)
out = {p: coefficients(vals[p], degree[p]) for p in params}
print("seed F(0..4), linear:", vals[seed][:5], out[seed][0])
print("shapes, positive linear, positive coefficients, total coefficients:",
      len(params), sum(x[0]>0 for x in out.values()),
      sum(x[1] for x in out.values()), sum(degree.values()))
print("direct checks:", len(checks)*3)
for p in checks:
    print("orientation/seam", p, "F(2)", vals[p][2], "linear", out[p][0])
for m in ms:
    p = min((p for p in params if p[0]==m), key=lambda p: out[p][0])
    print("minimum at m:", p, out[p][0])
pairs = [(p, (*p[:3],3)) for p in params if p[-1]==2 and (*p[:3],3) in out]
swaps = [(p, (p[0],p[2],p[1],p[3])) for p in params
         if p[1]<p[2] and (p[0],p[2],p[1],p[3]) in out]
for name, pairset in (("q=3 versus q=2",pairs), ("tall versus wide",swaps)):
    print(name, "greater/equal/less",
          [sum((out[y][0]>out[x][0])-(out[y][0]<out[x][0])==s for x,y in pairset)
           for s in (1,0,-1)])
for p in params:
    if out[p][0] <= 0 or not out[p][2]:
        print("inspect", p, endpoints(*p), out[p])
```
