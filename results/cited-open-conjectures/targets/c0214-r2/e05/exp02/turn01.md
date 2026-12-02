```python
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod
from operator import mul

nus = [(5, 4, 2, 1), (6, 4, 3, 1), (6, 5, 3, 2)]
pairs = [(r, w) for r in range(3, 6) for w in range(5, 8)]
orients = sorted(set(pairs) | {(w, r) for r, w in pairs})
T = max(r*w + sum(nu) for r, w in pairs for nu in nus) + 1

def shifted(nu):
    return {(i, i+j) for i, n in enumerate(nu) for j in range(n)}

def marked(cells, mark):
    cells = sorted(cells)
    bit = {c: 1 << k for k, c in enumerate(cells)}
    ideals = [0]
    for i, j in cells:
        pred = bit.get((i-1, j), 0) | bit.get((i, j-1), 0)
        ideals += [a | bit[i, j] for a in ideals if a & pred == pred]
    index = {a: k for k, a in enumerate(ideals)}
    edges = [[(k, index[a | b]) for k, a in enumerate(ideals)
              if not a & b and (a | b) in index] for b in bit.values()]
    full = index[(1 << len(cells)) - 1]
    selected = [k for k, a in enumerate(ideals) if a & bit[mark]]
    lo = [int(a == 0) for a in ideals]
    hi = [int(k == full) for k in range(len(ideals))]
    L, U, total = [], [], []
    for q in range(T+1):
        assert lo[full] == hi[index[0]]
        L.append([lo[k] for k in selected])
        U.append([hi[k] for k in selected])
        total.append(lo[full])
        if q < T:
            # Add the cells of an ideal difference in row-major order exactly once.
            for group in edges:
                for i, j in group:
                    lo[j] += lo[i]
            for group in reversed(edges):
                for i, j in group:
                    hi[i] += hi[j]

    M = [[sum(map(mul, L[v], U[t-v])) for v in range(t+1)]
         for t in range(T+1)]
    for t, row in enumerate(M):
        assert row[0] == 0 and row[-1] == total[t]
        assert all(x <= y for x, y in zip(row, row[1:]))
    return M

rect = {(r, w): marked({(i, j) for i in range(r) for j in range(w)}, (r-1, 0))
        for r, w in orients}
tail = {nu: marked(shifted(nu), (0, nu[0]-1)) for nu in nus}
for r, w in orients:
    for t in range(1, T+1):
        A, B = rect[r, w][t], rect[w, r][t]
        den = prod(i+j+1 for i in range(r) for j in range(w))
        assert A[-1]*den == prod(t+i+j for i in range(r) for j in range(w))
        assert all(A[v] + B[t-v] == A[-1] for v in range(t+1))

def interval_size(lam, mu):
    @cache
    def count(i, previous):
        if i == len(lam):
            return 1
        lower = mu[i] if i < len(mu) else 0
        upper = min(lam[i], max(0, previous-1))
        return sum(count(i+1, x) for x in range(lower, upper+1))
    return count(0, lam[0]+1)

H, hits, positive, zero = {}, [], 0, 0
for nu in nus:
    for r, w in orients:
        b = nu[0]
        lam = tuple(range(b+w+r-1, b+w-1, -1)) + nu
        mu = tuple(range(b+r-1, b-1, -1))
        R = {(i, b+r-1+j) for i in range(r) for j in range(w)}
        S = {(i+r, j+r) for i, j in shifted(nu)}
        assert shifted(lam) - shifted(mu) == R | S and not R & S
        assert [(i, j) for i, j in R if (i+1, j) in S] == [(r-1, r+b-1)]
        d = len(R) + len(S)
        F = []
        for t in range(d+2):
            A, B = rect[r, w][t], tail[nu][t]
            F.append(sum(A[v]*(B[v]-B[v-1]) for v in range(1, t+1)))
        assert F[:3] == [0, 1, interval_size(lam, mu)]

        C, row = [], F
        while row:
            C.append(row[0])
            row = [y-x for x, y in zip(row, row[1:])]
        assert C.pop() == 0 and all(x > 0 for x in C[1:])

        # N[j] = d! [t^j] F(t), from the Newton expansion in binom(t,k).
        D = factorial(d)
        N, falling = [0]*(d+1), [1]
        for k, c in enumerate(C):
            scale = c*(D // factorial(k))
            for j, a in enumerate(falling):
                N[j] += scale*a
            falling = [x-k*y for x, y in zip([0]+falling, falling+[0])]
        h = sum(Fraction((-1)**(k-1)*C[k], k) for k in range(1, d+1))
        assert h == Fraction(N[1], D) and N[0] == 0 and sum(N) == D
        H[nu, r, w] = h
        positive += sum(x > 0 for x in N[1:])
        zero += sum(x == 0 for x in N[1:])
        negatives = [(j, x) for j, x in enumerate(N) if x < 0]
        if negatives:
            hits.append((lam, mu, d, negatives, C))

for nu in nus:
    print("nu =", nu, "; (r,w): H(r,w), H(w,r)")
    for r, w in pairs:
        print((r, w), str(H[nu, r, w]), str(H[nu, w, r]))
key = min(H, key=H.get)
print("distinct shapes:", len(H), "positive nonconstant coefficients:", positive,
      "zero nonconstant coefficients:", zero, "minimum H:", key, str(H[key]))
if all(h > 0 for h in H.values()):
    ratio, nu, r, w = max((max(H[nu,r,w], H[nu,w,r])/min(H[nu,r,w], H[nu,w,r]),
                            nu, r, w) for nu in nus for r, w in pairs)
    print("largest orientation factor:", str(ratio), "at", nu, (r,w))
print("negative-coefficient certificates (lambda,mu,d,[(j,d!*[t^j]F)],C):", hits)
```
