```python
from collections import Counter, defaultdict
from sympy import primerange

primes = list(primerange(503, 20001))
K = 250
pairs = defaultdict(list)
for u in (-1, 0, 1, 2):
    for v in (-1, 0, 1, 2):
        pairs[u + 2*v].append((u, v, u*u + v*v,
                               int(u not in (0, 1)) + int(v not in (0, 1))))

def convolution(f, g):
    c = Counter()
    for i, u in f.items():
        for j, v in g.items():
            c[i+j] += u*v
    return {i: v for i, v in c.items() if v}

def autocorrelation(f):
    c = Counter()
    for i, u in f.items():
        for j, v in f.items():
            if i >= j:
                c[i-j] += u*v
    return {i: v for i, v in c.items() if v}

def assemble(L, R, D):
    h = dict(L)
    for i, v in R.items():
        assert D-i not in h
        h[D-i] = v
    return h

print("primes:", len(primes), "endpoints:", primes[0], primes[-1], flush=True)
for a, b in ((3,5), (3,7), (3,11), (5,7), (5,11), (7,11)):
    m = a*b
    A = {0: 1, a: 1, b: 1, a+b: 1}
    B = Counter(A)
    for k in (0, m):
        B.update({k: 1, k+1: 2, k+2: 1})
    C = convolution(B, A)
    assert sum(B.values()) + sum(A.values()) == 16
    assert sum(v*v for v in B.values()) + sum(v*v for v in A.values()) == 22

    states = [({0: 2}, {0: 1}, 5, 0)]
    peak = 1
    locked = None
    for j in range(1, K+1):
        nxt = []
        for L, R, sq, exc in states:
            rem = C.get(j, 0) - sum(u*R.get(j-i, 0) for i, u in L.items())
            for u, v, cost, extra in pairs[rem]:
                q, e = sq + cost, exc + extra
                if e > 2 or q + (2-e) > 22:
                    continue
                ll = L if not u else {**L, j: u}
                rr = R if not v else {**R, j: v}
                nxt.append((ll, rr, q, e))
        states = nxt
        peak = max(peak, len(states))
        if (len(states) == 1 and states[0][:2] == (B, A)
                and states[0][2:] == (22, 2)):
            locked = j
            break

    pending = [(L, R, q, e) for L, R, q, e in states if q < 22]
    complete = [(L, R) for L, R, q, e in states if q == 22]
    assert (B, A) in complete or j < m+2
    print("m", m, "depth", j, "peak", peak, "locked", locked,
          "complete", len(complete), "pending", len(pending), flush=True)
    for L, R, q, e in pending[:5]:
        print(" pending:", sorted(L.items()), sorted(R.items()), "norm", q, "exceptions", e)

    hits = 0
    for L, R in complete:
        if L == B and R == A:
            continue
        for p in primes:
            D = p+a+b
            F, H = assemble(B, A, D), assemble(L, R, D)
            if autocorrelation(F) == autocorrelation(H):
                hits += 1
                if hits <= 3:
                    print(" EXACT NONTRIVIAL MATCH:", m, p, sorted(H.items()), flush=True)
    print("m", m, "nontrivial full matches from completed branches", hits, flush=True)
```
