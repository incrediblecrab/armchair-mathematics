```python
from fractions import Fraction
from itertools import accumulate, product
from math import comb, factorial, prod

def shape(N, s, B):
    phi = [i for i in range(1, N + 1) for _ in range(1 if i % 2 else s)]
    def partition(bound):
        rows = [sum(a + b <= bound for b in phi[i:]) for i, a in enumerate(phi)]
        rows = [v for v in rows if v]
        assert all(a > b for a, b in zip(rows, rows[1:]))
        return rows
    lam, mu = partition(B), partition(12)
    cells = {(i, j) for i in range(len(phi)) for j in range(i, len(phi))
             if 13 <= phi[i] + phi[j] <= B}
    assert cells == {(i, i+k) for i, a in enumerate(lam)
                     for k in range(mu[i] if i < len(mu) else 0, a)}
    lo = {i+j for i,j in cells if (i-1,j) not in cells and (i,j-1) not in cells}
    hi = {i+j for i,j in cells if (i+1,j) not in cells and (i,j+1) not in cells}
    assert len(lo) == len(hi) == 1
    return lam, mu, len(cells), hi.pop() - lo.pop() + 1

def path(dx, dy):
    return comb(dx + dy, dx) if min(dx, dy) >= 0 else 0

def pfaff(A):
    n = len(A)
    assert n % 2 == 0
    prev = sign = 1
    for k in range(0, n-2, 2):
        j = next((j for j in range(k+1, n) if A[k][j]), None)
        if j is None:
            return 0
        b = k+1
        if j != b:
            A[j], A[b] = A[b], A[j]
            for row in A:
                row[j], row[b] = row[b], row[j]
            sign = -sign
        pivot, u, v = A[k][b], A[k], A[b]
        for i in range(k+2, n):
            ai, ui, vi = A[i], u[i], v[i]
            for j in range(i+1, n):
                x, rem = divmod(pivot*ai[j] - ui*v[j] + vi*u[j], prev)
                assert rem == 0
                ai[j], A[j][i] = x, -x
        prev = pivot
    return sign*A[-2][-1]

def omega(lam, mu, t):
    # Row i (1-based) has east steps at heights i+entry, ending
    # at (lambda_i,t+i-1). Positive inner rows start at (mu_i,i).
    # In a diagonal row the first east step fixes its starting height;
    # remove that step, leaving a free source at (1,y).
    r, p = len(lam), len(mu)
    odd = (r-p) % 2
    n = p+r+odd
    A = [[0]*n for _ in range(n)]
    def put(i, j, x):
        A[i][j], A[j][i] = x, -x
    F, prefix = [], []
    for i, a in enumerate(lam):
        e = t+i
        for k, b in enumerate(mu):
            put(k, p+i, path(a-b, e-k-1))
        f = [path(a-1, e-y) for y in range(p+1, t+r)]
        pref = list(accumulate(f, initial=0))
        for j in range(i):
            # Sum the ordered two-source minors over y<z.
            kij = sum(x*y for x,y in zip(prefix[j], f)) - sum(
                  x*y for x,y in zip(pref, F[j]))
            put(p+j, p+i, kij)
        if odd:
            put(p+i, n-1, pref[-1])
        F.append(f)
        prefix.append(pref)
    return (-1)**(p*(p-1)//2) * pfaff(A)

def small_count(lam, mu, t):
    # Independent sublevel-diagram DP: the t-1 intermediate strict
    # partitions are nested, and every such multichain gives one filling.
    from itertools import combinations_with_replacement
    prev = None
    for i, a in enumerate(lam):
        b = mu[i] if i < len(mu) else 0
        nxt = {}
        for v in combinations_with_replacement(range(b, a+1), t-1):
            nxt[v] = 1 if prev is None else sum(
                c for u,c in prev.items() if all(y == 0 or x > y for x,y in zip(u,v)))
        prev = nxt
    return sum(prev.values())

def times_linear(co, a, b):
    out = [0]*(len(co)+1)
    for i, x in enumerate(co):
        out[i] += a*x
        out[i+1] += b*x
    return out

def evaluate(co, x):
    v = 0
    for a in reversed(co):
        v = x*v+a
    return v

def experiment(N, s, B):
    lam, mu, m, h = shape(N, s, B)
    eps = (m-h) % 2
    D = (m-h)//2
    vals = [omega(lam, mu, t) for t in range(1, D+3)]
    assert vals[0] == 1
    assert vals[1:3] == [small_count(lam, mu, t) for t in (2,3)]

    # m! times an order polynomial is integral in the power basis.
    # After division by the monic rising factorial, write the quotient
    # as A(z)+t B(z) over Z[z]. In the antisymmetric case 2A=(h-1)B,
    # so the additional factor 2 makes the scaled G integral as well.
    scale = 2*factorial(m)
    nodes, diff = [], []
    for t, v in enumerate(vals[:-1], 1):
        nodes.append(t*(t+h-1))
        q, rem = divmod(scale*v, prod(range(t,t+h))*(2*t+h-1)**eps)
        assert rem == 0
        diff.append(q)
    newton = []
    for k in range(D+1):
        newton.append(diff[0])
        nex = []
        for i, (a,b) in enumerate(zip(diff, diff[1:])):
            q, rem = divmod(b-a, nodes[i+k+1]-nodes[i])
            assert rem == 0
            nex.append(q)
        diff = nex
    G = [newton[-1]]
    for i in range(D-1, -1, -1):
        G = times_linear(G, -nodes[i], 1)
        G[0] += newton[i]
    co = [G[-1]]
    for a in reversed(G[:-1]):
        co = [0] + times_linear(co, h-1, 1)
        co[0] += a
    if eps:
        co = times_linear(co, h-1, 2)
    for j in range(h):
        co = times_linear(co, j, 1)
    assert len(co) == m+1 and co[0] == 0 and co[-1] > 0
    assert co[1] == factorial(h-1)*(h-1)**eps*G[0]
    assert all(evaluate(co, t) == scale*v for t,v in enumerate(vals, 1))
    L = Fraction(co[1], scale)
    neg = [i for i,c in enumerate(co) if c < 0]
    zeros = [i for i,c in enumerate(co) if i and c == 0]
    print((N,s,B), "m,h=", (m,h), "Omega(2),Omega(3)=", vals[1:3],
          "L=", L, "negative degrees=", neg, "positive-degree zeros=", zeros,
          flush=True)
    if neg:
        j = neg[0]
        print("CERTIFICATE:", "lambda=", lam, "mu=", mu, "degree=", j,
              "coefficient=", Fraction(co[j], scale),
              "Omega(1)..Omega(D+1)=", vals[:-1], flush=True)
    return m, L, len(neg), len(zeros)

results = {k: experiment(*k) for k in product((12,13,14), (2,3,4), (17,19))}
key = min(results, key=lambda k: results[k][1])
print("positive-degree coefficients tested:", sum(v[0] for v in results.values()),
      "negative:", sum(v[2] for v in results.values()),
      "zero:", sum(v[3] for v in results.values()),
      "minimum L:", key, results[key][1])
```
