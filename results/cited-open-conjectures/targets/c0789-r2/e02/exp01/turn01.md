```python
import numpy as np
from itertools import product

p = 43
q = [pow(4, r, p) for r in range(7)]
T, U = np.divmod(np.arange(p * p), p)

def marks(d, b):
    # Each coordinate is c + a*t + h*u.
    rows = [(0, x, 1, 0, 0) for x in (1, 6, 36, 2, 12, 29)]
    rows.append((0, 0, -1, 0, 0))
    for k in range(3):
        m = pow(6, k, p)
        for x, e in [(0, 1), (d, -1)]:
            rows.append((2**k % 7, m*x % p, e, m, 0))
        for x, e in [(0, 1), (2, 1), (b, -1), (b+3, -1)]:
            rows.append((3*2**k % 7, m*x % p, e, 0, m))
    return np.array(rows, dtype=np.int64).T

def verify(D):
    G = list(product(range(p), range(7), (1, -1)))
    index = {g: j for j, g in enumerate(G)}
    A = np.zeros((602, 602), dtype=np.int32)
    for j, (y, i, f) in enumerate(G):
        for x, k, e in D:
            A[j, index[((y + q[i]*x) % p, (i+k) % 7, f*e)]] = 1
    P = np.zeros_like(A)
    for j, (x, i, e) in enumerate(G):
        P[j, index[x, i, -e]] = 1
    target = 24*np.eye(602, dtype=np.int32) + 1 - P
    assert np.all(A.sum(0) == 25) and np.all(A.sum(1) == 25)
    assert np.array_equal(A @ A.T, target) and np.array_equal(A.T @ A, target)

I, _, E, _, _ = marks(9, 15)
R = (I[:, None] - I[None, :]) % 7
np.fill_diagonal(R, -1)
pairs = [np.where(R == r) for r in range(7)]
assert [len(i) for i, j in pairs] == [84] + [86]*6
target0 = np.array([z for z in range(86) if z % p != 0])
offset = 86*np.arange(p*p)[:, None]

seed = (9, 15)
passing = []
perfect_hist = np.zeros(7, dtype=np.int64)
best_total = -1
winners = 0

for d, b in [seed] + [z for z in product(range(p), repeat=2) if z != seed]:
    _, c, _, a, h = marks(d, b)
    i, j = pairs[0]
    codes = (c[i] - c[j]) % p + p*(E[i] != E[j])
    if not np.array_equal(np.sort(codes), target0):
        if (d, b) == seed:
            print("Seed failed layer 0:", sorted(set(target0) - set(codes)))
        continue
    passing.append((d, b))
    X = (c + T[:, None]*a + U[:, None]*h) % p
    counts = np.empty((p*p, 6), dtype=np.int64)
    M = [int(np.sum((c*E)[I == r])) % p for r in range(7)]
    moments = []
    for r in range(1, 7):
        i, j = pairs[r]
        x = (X[:, i] - q[r]*X[:, j]) % p
        signs = E[i]*E[j]
        moment = int(np.sum(x[0]*signs)) % p
        assert moment == 5*(M[r] - q[r]*M[-r]) % p
        moments.append(moment)
        codes = x + p*(signs < 0)
        freq = np.bincount((offset + codes).ravel(), minlength=p*p*86)
        counts[:, r-1] = np.count_nonzero(freq.reshape(-1, 86), axis=1)
    assert np.array_equal(counts, counts[:, ::-1])  # Inversion pairs r with -r.
    perfect = np.sum(counts == 86, axis=1)
    hist = np.bincount(perfect, minlength=7)
    perfect_hist += hist
    totals = 84 + counts.sum(1)
    k = int(np.argmax(totals))
    record = (d, b, int(T[k]), int(U[k]), counts[k].tolist())
    if (d, b) == seed:
        print("Seed: layer 0 exact; signed moments r=1..6:", moments)
        print("Seed: perfect-layer histogram 0..6:", hist.tolist())
        print("Seed: best distinct differences out of 600:", int(totals[k]), record)
    if totals[k] > best_total:
        best_total, best_record = int(totals[k]), record
    for k in np.flatnonzero(perfect == 6):
        D = [(int(x), int(i), int(e)) for x, i, e in zip(X[k], I, E)]
        verify(D)
        winners += 1
        print("VERIFIED (d,b,t,u), D:", (d, b, int(T[k]), int(U[k])), D)

print("Layer-0 survivors out of 1849:", len(passing), sorted(passing))
print("Translation tuples tested after layer 0:", len(passing)*p*p)
print("Perfect nonzero layers per tuple, histogram 0..6:", perfect_hist.tolist())
if passing:
    print("Overall best distinct differences out of 600; (d,b,t,u,counts):",
          best_total, best_record)
print("Certified counterexamples:", winners)
```
