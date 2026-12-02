```python
from bisect import bisect_left
from collections import Counter, deque
from itertools import permutations
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring

K = 11
R, z, u = ring("z,u", ZZ)
Q = [R.one, R.one]

# F = sum z^s/(s!)^2, G = zF', u = G/F.
# Write Gessel's width-k determinant as z^(-h) F^k Q_k(z,u).
# The Toda identity computes Q_k by exact polynomial divisions.
for k in range(1, K):
    h = k * (k - 1) // 2
    def theta(q):
        return (k*u - h)*q + z*q.diff(z) + (z-u*u)*q.diff(u)
    e = theta(Q[k])
    Q.append((Q[k]*theta(e) - e*e).exquo(Q[k-1]))

def exactdiv(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q

def moment_column(k):
    h = k * (k - 1) // 2
    groups = [[] for _ in range(h+1)]
    for (a, j), c0 in Q[k].items():
        assert 0 <= a <= h and 0 <= j <= k
        groups[h-a].append((j, int(c0)))
    # v[j] = (r!)^2 [z^r] F^(k-j) G^j.
    # theta F = G and theta G = zF give a triangular recurrence.
    v = [1] + [0]*k
    window = deque(maxlen=h+1)
    r = 0
    while True:
        window.append(v)
        if r >= h:
            s = r-h
            total = 0
            for b in range(h, -1, -1):
                row = window[b]
                total += sum(c0*row[j] for j, c0 in groups[b])
                if b:
                    total = exactdiv(total, (s+b)**2)
            yield total
        r += 1
        w = [0]*(k+2)
        for j in range(k, -1, -1):
            w[j] = exactdiv((k-j)*w[j+1] + (j*r*r*v[j-1] if j else 0), r)
        v = w

gens = [None] + [moment_column(k) for k in range(1, K+1)]
M = [[] for _ in range(K+1)]
P = [[] for _ in range(K+1)]

def ensure(kmax, smax):
    for k in range(1, kmax+1):
        for s in range(len(M[k]), smax+1):
            x = next(gens[k])
            lower = M[k-1][s] if k > 1 else int(s == 0)
            assert x >= lower
            M[k].append(x)
            P[k].append(x-lower)

ensure(K, 7)
for s in range(1, 8):
    counts = Counter()
    for perm in permutations(range(s)):
        tails = []
        for x in perm:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        counts[len(tails)] += 1
    assert all(P[k][s] == counts[k] for k in range(1, K+1))

def H(k, s):
    x = M[k]
    return x[s-1]*x[s+1] - x[s]*x[s]

def C(k, s):
    x, y = M[k], M[k-1]
    return x[s-1]*y[s+1] + x[s+1]*y[s-1] - 2*x[s]*y[s]

T = 2
print("COLUMN: k, first moment certificate t, first certified column-tail index", flush=True)
print("DEGREE: d, common T, max N, finite checks, positive, zero, "
      "smallest positive (D,m,n,A,B)", flush=True)
for k in range(2, K+1):
    bound = k*k*(k-1)**2
    for t in range(1, 2501):
        ensure(k, t+2)
        ht = H(k,t)
        if ht > 0 and ht >= C(k,t) and H(k,t+1) >= bound*ht:
            break
    else:
        print("No column certificate by t=2500 at width", k, flush=True)
        break

    # Extend the infinite certificate backwards using actual column minors.
    p = P[k]
    bad = [s for s in range(1, t) if p[s-1]*p[s+1] < p[s]**2]
    Tk = max(k+1, 1+max(bad, default=0))
    assert Tk <= t and p[Tk-1] > 0
    T = max(T, Tk)
    print("COLUMN", k, t, Tk, flush=True)
    if k == 2:
        print("example (H_t,C_t,H_next,bound*H_t):",
              (ht, C(k,t), H(k,t+1), bound*ht), flush=True)

    d, J = k+1, k
    if d < 4:
        continue
    c = (J-1)**2
    Nprev, positive, zeros, best = 2, 0, 0, None
    for m in range(2, T):
        ensure(J, m)
        weights = [P[d-j][m] for j in range(1,J)]
        W = c + sum(weights)
        N = max(m, Nprev)
        while True:
            if N > 12000:
                raise RuntimeError(f"short-side sufficient bound not reached: {d=}, {m=}")
            ensure(J, N+1)
            x, xn, y = M[J][N], M[J][N+1], M[J-1][N]
            if xn > c*x and xn-x >= W*y:
                break
            N += 1
        Nprev = N
        left = [(P[d-j][m-1], P[d-j][m], P[j]) for j in range(1,J+1)]
        for n in range(m, N):
            A = sum(a*col[n+1] for a, b, col in left)
            B = sum(b*col[n] for a, b, col in left)
            D = A-B
            if D < 0:
                print("COUNTEREXAMPLE (m,n,d,A,B,D)", m,n,d,A,B,D, flush=True)
                raise SystemExit
            if D:
                positive += 1
                if best is None or D < best[0]:
                    best = (D,m,n,A,B)
            else:
                zeros += 1
                assert d >= m+n, (d,m,n)
    print("DEGREE", d,T,Nprev,positive+zeros,positive,zeros,best, flush=True)
```
