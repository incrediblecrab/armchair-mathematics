```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail

def en_hvector(a, b):
    # Hilbert series of S/I_t(M) is P(z)/(1-z)^5 at expected height 4.
    t = len(a)
    P = Counter({0: 1})
    for j in range(1, 5):
        row_shifts = [sum(a[i] for i in I) for I in
                      combinations_with_replacement(range(t), j - 1)]
        for J in combinations(range(len(b)), t + j - 1):
            base = sum(a) + sum(b[i] for i in J)
            for s in row_shifts:
                P[base + s] += (-1)**j
    P = {e: v for e, v in P.items() if v}
    A = tuple(sum(v * comb(k - e + 3, 3) for e, v in P.items() if e <= k)
              for k in range(max(P) - 3))
    assert min(A) >= 0
    for k in range(max(P) + 1):
        assert P.get(k, 0) == sum((-1)**j * comb(4, j) * A[k-j]
                                  for j in range(5) if 0 <= k-j < len(A))
    # Independent degree check: [z^4] prod(1+b_j*z)/prod(1-a_i*z).
    coeff = [1, 0, 0, 0, 0]
    for v in b:
        for k in range(4, 0, -1):
            coeff[k] += v * coeff[k-1]
    for v in a:
        for k in range(1, 5):
            coeff[k] += v * coeff[k-1]
    assert sum(A) == coeff[4]
    return A

def height_obstruction(a, b, d):
    t, q = len(a), len(b)
    low = [set(J) for J in combinations(range(q), t)
           if sum(a) + sum(b[i] for i in J) <= d]
    if not low:
        return "no minor of degree <= d"
    # If each low minor uses >=k columns of U, Laplace expansion puts
    # I(Y)_d inside I_k(M_U), of height <= (t-k+1)(|U|-k+1).
    for u in range(1, q + 1):
        for U in combinations(range(q), u):
            k = min(len(J.intersection(U)) for J in low)
            if k and (t-k+1)*(u-k+1) < 4:
                return f"u={u}, k={k}, height<={ (t-k+1)*(u-k+1) }"
    return None

for d in (3, 4):
    omega = sorted((w for w in compositions(d, 5) if d not in w[1:4]),
                   reverse=True)
    H = [sum(w[i]*d**(3-i) for i in range(4)) for w in omega]
    assert len(H) == comb(d+4, 4)-3 and H[0] == d**4
    if d == 3:
        assert omega[5] == (1, 2, 0, 0, 0) and H[5] == 45
    ci = Counter({0: 1})
    for _ in range(4):
        ci = Counter({k: sum(ci[k-i] for i in range(d))
                      for k in range(max(ci) + d)})
    for t in (2, 3):
        counts, rejected_hits = Counter(), Counter()
        viable = []
        for a in combinations_with_replacement((0, 1), t):
            for b in combinations_with_replacement((1, 2, 3), t+3):
                counts["profiles"] += 1
                A = en_hvector(a, b)
                n, h = sum(A), sum(A[:3*d-4])  # h_Y(3d-5), inclusive
                r = 4+n-h
                if not (n < d**4 and 4 <= r <= comb(d+4, 4)):
                    continue
                counts["in size/r range"] += 1
                residual, bound = d**4-n, H[r-4]  # zero-based H'_(r-3)
                gap = residual-bound
                if gap > 0:
                    counts["raw strict hits"] += 1
                reason = height_obstruction(a, b, d)
                if reason is None and any(v > ci[k] for k, v in enumerate(A)):
                    # Reduction modulo a hyperplane missing X gives A_X -> A_Y.
                    reason = "h-vector exceeds that of complete intersection"
                if reason:
                    if gap > 0:
                        rejected_hits[reason] += 1
                    continue
                counts["not excluded"] += 1
                counts["surviving strict hits"] += int(gap > 0)
                viable.append((gap, a, b, n, h, r, residual, bound))
        print(f"d={d} t={t}:",
              [(s, counts[s]) for s in ("profiles", "in size/r range",
               "raw strict hits", "not excluded", "surviving strict hits")])
        print("  raw strict-hit obstructions:", dict(rejected_hits))
        if viable:
            print("  largest gap by deficiency:",
                  {g: max(v[0] for v in viable if v[5]-4 == g)
                   for g in sorted({v[5]-4 for v in viable})})
            print("  rows (gap,a,b,n,h,r,residual,H), closest and all r>4:")
            for v in sorted(viable, reverse=True):
                if v[0] == max(x[0] for x in viable) or v[5] > 4:
                    print("   ", v)
```
