```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd

N = 100
stride = N + 1
mask = (1 << stride) - 1
states = [s for s in product("-OJ", repeat=2) if s != ("O", "O")]
edges = [[(states.index((v, w)), w) for w in "-OJ"
          if not (v == w == "O" or u == w == "J")] for u, v in states]
shift = {"-": 0, "O": stride, "J": 1}

# Bit a*stride+b records a walk with a outer and b inner selections.
dp = [[int(s == t) for t in range(len(states))] for s in range(len(states))]
def profiles(bits, L):
    return [(a, row.bit_length() - 1) for a in range(L // 2 + 1)
            if (row := (bits >> (a * stride)) & mask)]

def optimum(points, L):
    hull = []
    for r in points:
        while len(hull) >= 2:
            p, q = hull[-2:]
            if (q[0]-p[0])*(r[1]-q[1]) < (q[1]-p[1])*(r[0]-q[0]):
                break
            hull.pop()
        hull.append(r)
    for p, q in zip(hull, hull[1:]):
        if p[0] <= p[1] and q[0] >= q[1]:
            x, y = p[1]-q[1], q[0]-p[0]
            g = gcd(x, y)
            x, y = x//g, y//g
            M = max(x*a + y*b for a, b in points)
            assert M == x*p[0]+y*p[1] == x*q[0]+y*q[1]
            t = F(q[0]-q[1], q[0]-q[1]+p[1]-p[0])
            z = t*p[0]+(1-t)*q[0]
            assert z == t*p[1]+(1-t)*q[1] == F(M, x+y)
            return z/L, (x, y), M, p, q, t
    raise AssertionError(hull)

def recover(L, start, a, b):
    @lru_cache(None)
    def walk(k, s, a, b):
        if min(a, b) < 0 or a+b > k:
            return None
        if not k:
            return "" if s == start else None
        for t, w in edges[s]:
            tail = walk(k-1, t, a-(w=="O"), b-(w=="J"))
            if tail is not None:
                return w + tail
    word = walk(L, start, a, b)
    assert word is not None and word.count("O") == a and word.count("J") == b
    assert all(not (word[i] == word[(i+1)%L] == "O" or
                    word[i] == word[(i+2)%L] == "J") for i in range(L))
    return word

period = "JJO-O"
anchors = [states.index((period[i-1], period[i])) for i in range(5)]
results = {}
for L in range(1, N+1):
    new = [[0]*len(states) for _ in states]
    for s, row in enumerate(dp):
        for v, bits in enumerate(row):
            for t, w in edges[v]:
                new[s][t] |= bits << shift[w]
    dp = new
    if L < 8 or L % 2:
        continue
    trace = anchored = 0
    for s in range(len(states)):
        trace |= dp[s][s]
        if s in anchors:
            anchored |= dp[s][s]
    points = profiles(trace, L)
    if L == 8:
        direct = {(w.count("O"), w.count("J")) for w in product("-OJ", repeat=L)
                  if all(not (w[i] == w[(i+1)%L] == "O" or
                              w[i] == w[(i+2)%L] == "J") for i in range(L))}
        assert trace == sum(1 << (a*stride+b) for a, b in direct)
    z, weights, M, p, q, t = optimum(points, L)
    alpha = max(a+b for a, b in points)
    assert all(3*a+2*b <= 2*L for a, b in points)
    results[L] = (z, weights, M, alpha)
    if L <= 16:
        az, _, _, ap, aq, at = optimum(profiles(anchored, L), L)
        cert = []
        for prob, (a,b) in [(at, ap), (1-at, aq)]:
            if prob:
                s = next(s for s in anchors if (dp[s][s] >> (a*stride+b)) & 1)
                cert.append((str(prob), "".join(states[s]), recover(L, s, a, b)))
        print("base L, optimum, weights, M, alpha, extendible marginal, mixture:",
              L, z, weights, M, alpha, az, cert)
    if z < F(3,8):
        x,y = weights
        print("STRICT WITNESS L,x,y,W,M,8M-3W:", L,x,y,L*(x+y),M,8*M-3*L*(x+y))

worst = min(row[0] for row in results.values())
print("minimum marginal:", worst, "at", [L for L,r in results.items() if r[0]==worst])
print("exact scan grouped by (2L/5 - L/chi_f, optimal integer weights, floor(4L/5)-alpha):")
groups = {}
for L,(z,w,M,alpha) in results.items():
    groups.setdefault((str(F(2*L,5)-L*z),w,4*L//5-alpha), []).append(L)
for key, lengths in groups.items():
    print(key, lengths)
```
