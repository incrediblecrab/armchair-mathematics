```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial
import numpy as np

def parts(mask):
    return tuple(i + 1 for i in reversed(range(mask.bit_length())) if mask >> i & 1)

def contained(mu, lam):
    return len(mu) <= len(lam) and all(a <= b for a, b in zip(mu, lam))

def diagram(lam):
    return {(i, j) for i, length in enumerate(lam, 1) for j in range(i, i + length)}

def connected(S):
    reached = {next(iter(S))}
    stack = list(reached)
    while stack:
        i, j = stack.pop()
        for v in ((i-1,j), (i+1,j), (i,j-1), (i,j+1)):
            if v in S and v not in reached:
                reached.add(v)
                stack.append(v)
    return len(reached) == len(S)

def priority(S):
    return (sum(i == j for i, j in S) >= 2 and
            any((i+1,j) in S and (i,j+1) in S and (i+1,j+1) in S for i,j in S))

@cache
def rising(a, k):
    return factorial(a+k-1) // factorial(a-1)

@cache
def weights(n, E, N):
    return tuple(rising(N+1, r) * rising(E+1, n-r) for r in range(n+1))

Es = (1, 2, 3, 5, 10, 30, 100)
Ns = (0, 1, 2, 3, 5, 10, 30, 100)
grid = [(E, N) for E in Es for N in Ns]
stats = Counter()
minima = {}
uncertain = []
negative = []
ray_negative = []
examples = {}
for w in range(1, 8):
    small = [parts(i) for i in range(1 << (w-1))]
    large = [(w,) + p for p in small]
    Z = np.array([[int(contained(a,b)) for b in small] for a in small], dtype=object)
    R = np.array([[int(contained(a,b)) for b in large] for a in small], dtype=object)
    inv = np.eye(len(small), dtype=object)
    for j in range(len(small)):
        for k in range(j):
            if Z[k,j]:
                inv[:,j] -= inv[:,k]
    assert np.array_equal(Z @ inv, np.eye(len(small), dtype=object))

    # With x fixed at s+1, the exact filling count is
    # (Z^s R Z^(t-s-1))[mu,tail(lambda)]. R is the step that first includes x.
    # For the arm's linear coefficient we can set t=0 in this factor:
    # its discarded multiple of t is summed against the arm kernel, and
    # sum_s binom(s,k) binom(t-1-s+E,E+N) = binom(t+E,E+N+k+1)
    # has zero constant term. Thus only g(s)=(Z^s R Z^(-s-1))[mu,tail] is needed.
    # B[k]=(-1)^k Delta^k g(0), so the arm coefficient is
    # sum_k B[k] E!(N+k)!/(E+N+k+1)!.
    B = [R @ inv]
    for k in range(w*(w+1)//2):
        B.append(B[-1] - Z @ B[-1] @ inv)

    width_stats = Counter()
    for i, mu in enumerate(small):
        for j, lam in enumerate(large):
            if not R[i,j]:
                continue
            # Common leading rows can be dropped by diagonal translation;
            # first parts here already differ. Drop redundant common trailing rows.
            if len(mu) == len(lam) and mu[-1] == lam[-1]:
                continue
            S = diagram(lam) - diagram(mu)
            if not connected(S):
                continue
            n = len(S)-1
            q = [int(B[k][i,j]) for k in range(n+1)]
            assert B[n+1][i,j] == 0
            # Q(p)=sum q[k] p^k=sum A[r] p^r(1-p)^(n-r).
            # Integrating against p^N(1-p)^E on [0,1] gives exactly [t]F.
            # Hence (E+N+n+1)!/(E!N!) times [t]F is the integer
            # sum_r A[r] (N+1)^(rising r) (E+1)^(rising n-r).
            A = tuple(sum(comb(n-k, r-k)*q[k] for k in range(r+1))
                      for r in range(n+1))
            pflag = priority(S)
            for c in (stats, width_stats):
                c["cores"] += 1
                c["priority"] += pflag
                c["all_lengths_positive"] += (min(A) >= 0 and max(A) > 0)
                c["priority_all_lengths_positive"] += (pflag and min(A) >= 0 and max(A) > 0)
            if min(A) < 0 or max(A) == 0:
                uncertain.append((lam,mu,A))
                # On E=h*e,N=h*f the leading scaled coefficient is sum A[r] f^r e^(n-r).
                for e,f in ((1,0),(10,1),(3,1),(2,1),(1,1),(1,2),(1,3),(1,10)):
                    lead = sum(a * f**r * e**(n-r) for r,a in enumerate(A))
                    if lead < 0:
                        ray_negative.append((lam,mu,e,f,lead))
                        break
            for E,N in grid:
                num = sum(a*b for a,b in zip(A, weights(n,E,N)))
                den = factorial(E+N+n+1)
                val = Fraction(num*factorial(E)*factorial(N), den)
                stats["pairs"] += 1
                stats["positive_pairs"] += val > 0
                stats["zero_pairs"] += val == 0
                if val < 0:
                    negative.append((lam,mu,E,N,val))
                for label in (("all","priority") if pflag else ("all",)):
                    if label not in minima or val < minima[label][0]:
                        minima[label] = (val,lam,mu,E,N,A)
            if pflag and 5 <= len(S) <= 8 and 2 <= sum(a != 0 for a in A) <= 4:
                examples.setdefault(len(S), (lam,mu,A))
    print("width", w, dict(width_stats), flush=True)

print("TOTAL", dict(stats))
for label, result in minima.items():
    print("GRID MIN", label, result)
print("SMALL PRIORITY CERTIFICATES (lambda,mu,A)", examples)
print("UNRESOLVED BY NONNEGATIVE A", len(uncertain), uncertain[:4])
print("NEGATIVE LEADING RAYS", len(ray_negative), ray_negative[:4])
print("NEGATIVE INTEGER PAIRS", len(negative), negative[:4])
```
