```python
from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush

Q = (0, 1, 3)
L = [sum(1 << ((i-q) % 7) for q in Q) for i in range(7)]
coef = Counter()
for s in range(1, 128):
    j = 0
    for i in range(7):
        if s >> i & 1:
            j |= L[i]
    coef[j] += 1 if s.bit_count() % 2 else -1
coef = {j: a for j, a in coef.items() if a}
assert Counter(coef.values()) == {1: 7, -1: 21, 3: 7, -6: 1}

def positions(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def evaluate(n, C, t):
    full = (1 << n) - 1
    A = [((C << (k % n)) | (C >> (n - k % n))) & full for k in t]
    def meet(j):
        m = full
        while j:
            bit = j & -j
            m &= A[bit.bit_length()-1]
            j -= bit
        return m
    H = [meet(j) for j in L]
    N = sum(a * (1 << meet(j).bit_count()) for j, a in coef.items())
    return N, H, A

def certificate(n, C, t):
    N, H, A = evaluate(n, C, t)
    full = (1 << n) - 1
    witnesses = []
    for i in range(7):
        for k in range(i, 7):
            j = positions(L[i] & L[k])[0]
            assert ((full ^ H[i]) & (full ^ H[k]) & (full ^ A[j])) == full ^ A[j]
            witnesses.append((i, k, t[j] % n))
    print("certificate", dict(n=n, C=positions(C), B=positions(full ^ C), t=t,
          H=list(map(positions,H)), N=N, target=1 << C.bit_count(),
          witnesses=witnesses), flush=True)

t = tuple(range(7))
seed = sum(1 << q for q in Q)
N, H, A = evaluate(7, seed, t)
assert H == [1 << i for i in range(7)] and N == 8
print("seed: singleton branches, N=8, target=8", flush=True)

# For an edge e ending at position x, bit j is 1_C(x-j).
# The nonnegative cost for line l sums to 3*(|C|-w(l)) on a cycle.
out = [[(2*u+b, (2*u+b) % 64) for b in (0,1)] for u in range(64)]
incoming = [[] for _ in range(64)]
for u in range(64):
    for e,v in out[u]:
        incoming[v].append((u,e))
cost = [[(e & l).bit_count() if e & l != l else 0 for e in range(128)] for l in L]
seen = set()
lengths, ties = Counter(), Counter()
best_below = Fraction(0)
best_obj = None
tie_examples = []

for ell in range(7):
    loss = cost[ell]
    for root in range(64):
        # Cheapest possible return to the least vertex of this cycle.
        dist = [999]*64
        dist[root] = 0
        pq = [(0,root)]
        while pq:
            d,v = heappop(pq)
            if d != dist[v]:
                continue
            for u,e in incoming[v]:
                z = d + loss[e]
                if u >= root and z < dist[u]:
                    dist[u] = z
                    heappush(pq,(z,u))

        def dfs(u, used, n, C, spent):
            global best_below, best_obj
            for e,v in out[u]:
                d = spent + loss[e]
                if v < root or d + dist[v] > 6:
                    continue
                m, word = n+1, C | ((e & 1) << n)
                if v == root:
                    key = (m,word)
                    if key in seen:
                        continue
                    seen.add(key)
                    N,H,A = evaluate(m,word,t)
                    c = word.bit_count()
                    assert 3*(c-H[ell].bit_count()) == d
                    lengths[m] += 1
                    target = 1 << c
                    if N > target:
                        certificate(m,word,t)
                        raise SystemExit
                    if N == target:
                        ties[m] += 1
                        if 0 < c < m and len(tie_examples) < 12:
                            tie_examples.append((m,positions(word),N))
                    elif Fraction(N,target) > best_below:
                        best_below, best_obj = Fraction(N,target), (m,word,N,target)
                elif not (used >> v & 1):
                    dfs(v, used | (1 << v), m, word, d)
        dfs(root, 1 << root, 0, 0, 0)

print("consecutive shifts, all simple cycles with min deficit <=2:",
      sum(lengths.values()), "by length", sorted(lengths.items()))
print("ties", sum(ties.values()), sorted(ties.items()), "examples", tie_examples)
print("best strict loss among retained cycles:", best_below, best_obj)
print("All omitted cycles have N/2^|C| <= 7/8 by the union bound.")
```
