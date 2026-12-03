```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import numpy as np

# Finite box left after the uniform bounds: r<10, r<=h<2(k+10).
# Use the same-side pair certificate first; compute exact traces for
# every remaining case without using the read-k estimate in this box.
def trace_certificates(r, pending):
    words = ["1"*r + a + "1"*(r+1) + b + "1"*(r+2)
             for a, b in product("01", repeat=2)]
    L = len(words[0])
    states = sorted({w[:j] for w in words for j in range(L)})
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    M = np.zeros((2, n, n), dtype=object)
    for i, s in enumerate(states):
        for c in "01":
            t = s+c
            b = int(t in words)
            while t not in idx:
                t = t[1:]
            M[b, i, idx[t]] += 1
    # Pack the entire hit histogram into an integer; trace coefficients
    # are <=2^m, so distinct degrees never carry into each other.
    width = 1 + max(m for ms in pending.values() for m in ms)
    z = 1 << width
    X = M[0] + z*M[1]
    P = [np.eye(n, dtype=object)]
    for g in range(1, L):
        P.append(P[-1] @ (M[0]+M[1]))
    C = M.copy()
    worst = None
    for h in range(1, max(pending)+1):
        C = X @ C @ X
        for m in pending.get(h, ()):
            g = m-2*h-1
            H = []
            for b in (0, 1):
                v = int(np.sum(C[b]*P[g].T))
                H.append([(v >> (width*j)) & (z-1) for j in range(2*h+1)])
                assert v >> (width*(2*h+1)) == 0
            base = 1 << (m-3*r-3)
            assert sum(H[1]) == base and sum(H[0])+base == 1 << m
            for u in range(1, h+1):
                A, R = sum(H[0][-u:]), sum(H[1][:u])
                assert A < R, ("nonnegative trade", r,m,h,u,A,R)
                w = (Fraction(A,R), (r,m,h,u,A,R,base))
                if worst is None or w[0] > worst[0]:
                    worst = w
    return worst

totals = Counter()
for r in range(1, 10):
    k, L = 3*r+3, 3*r+5
    B = ((1<<L)-1) ^ (1<<r) ^ (1<<(2*r+2))
    pending = defaultdict(list)
    counts, thresholds = Counter(), Counter()
    for h in range(r, 2*(k+10)):
        for m in range(max(L, 2*h+1), L+2*h+1):
            mask = (1<<m)-1
            def rot(s):
                s %= m
                return ((B<<s)&mask) | (B>>(m-s))
            shifts = [rot(s) for s in range(-h, h+1) if s]
            assert B not in shifts  # S=B itself is always removed
            if m-k <= h or all(
                sum(not (v >> i & 1) for v in shifts) <= h
                for i in range(L) if B >> i & 1
            ):
                kind = "no admissions"
            else:
                ds = [(rot(s)&~B).bit_count() for s in range(1,h+1)]
                # Conditional probability of zero hits >= N/2^D.
                N, D = 1, 0
                for d in ds:
                    N *= ((1<<d)-1)**2
                    D += 2*d
                # Expected same-side hit pairs / P(anchor) = E/2^k.
                E = 2*sum((h-s)*(1<<(k-d)) for s,d in enumerate(ds,1))
                if (E << D) < (h*h//4)*N*(1<<k):
                    kind = "pair bound"
                else:
                    kind = "exact trace"
                    pending[h].append(m)
            counts[kind] += 1
            thresholds[kind] += h
    totals.update(thresholds)
    print("r", r, "representatives", dict(counts), "thresholds",dict(thresholds),
          "largest exact A/R and (r,m,h,u,A,R,base)",
          trace_certificates(r,pending) if pending else None, flush=True)
print("Strict losses certified by method (including all u):", dict(totals))
print("Large-r bound on sum(q_s) at r=10:", Fraction(1,4)+Fraction(5*10+26,1<<10),
      "; (7/8)^4 =", Fraction(7,8)**4)
```
