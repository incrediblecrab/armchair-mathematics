```python
import sys
from itertools import groupby
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

sys.set_int_max_str_digits(0)
start = monotonic()
lo, hi, degree = 145, 256, 512
one = Z(1)
fact = [one]
for n in range(1, degree + 1):
    fact.append(n * fact[-1])

# In the (n!)^2-scaled basis, multiplication uses binom(n,i)^2.
# Pairing i+j=n+1 in D*(xD')' - x*(D')^2 gives the second weight.
prod_weight, toda_weight = [], []
c = [one]
for n in range(degree):
    prod_weight.append([v*v for v in c])
    toda_weight.append([one] + [
        (c[i] - c[i-1])**2 for i in range(1, n//2 + 1)
    ])
    c = [one] + [a+b for a, b in zip(c, c[1:])] + [one]

prev = [one] + [Z(0)] * degree  # D_0
cur = [one] * (degree + 1)      # D_1
rows = {n: [one] for n in range(lo, hi + 1)}
for k in range(1, hi):
    # For n<=k, every permutation has LIS at most k. Compute n=k+1
    # by recurrence too, so the final entry of each row is not assigned.
    nxt = fact[:k+1]
    for n in range(k+1, degree-k+1):
        s = sum(w * cur[i] * cur[n+1-i]
                for i, w in enumerate(toda_weight[n]))
        if k != 1:  # D_0=1, so division by D_0 needs no subtraction.
            w = prod_weight[n]
            s -= sum(w[i] * prev[i] * nxt[n-i] for i in range(1, n+1))
        nxt.append(s)
    assert nxt[k+1] == fact[k+1] and nxt[k+2] == fact[k+2]-1, k
    for n in range(max(lo, k+1), hi+1):
        rows[n].append(nxt[n] - cur[n])
    prev, cur = cur, nxt
    if k in (64, 128, 192, 255):
        print("Toda through k =", k+1, "seconds =", round(monotonic()-start, 1),
              flush=True)

for n, row in rows.items():
    assert len(row) == n and min(row) > 0 and sum(row) == fact[n], n
print("Positive complete rows summing to n!:", len(rows), flush=True)

def certify(n, row):
    a = [Z(0), *row, Z(0)]
    trace = []
    while True:
        r = len(trace)
        b = [Z(0)]
        best = None
        for k in range(1, n+1):
            u, v, w = a[k-1:k+2]
            A, B = v*v, u*w
            value = A-B
            if value < 0:
                print("NEGATIVE (n,k,r) =", (n, k, r+1),
                      "\nu =", u, "\nv =", v, "\nw =", w,
                      "\nv^2-uw =", value, flush=True)
                sys.exit(0)
            b.append(value)
            if B:
                q = (10**6 * A) // B
                # Resolve equal floors exactly, not by their printed precision.
                if (best is None or q < best[0] or
                        (q == best[0] and A*best[3] < best[2]*B)):
                    best = (q, k, A, B)
        if best is None:
            trace.append((None, None))
            return trace
        q, k, A, B = best
        trace.append((k, int(q)))
        t = 2*A - 3*B
        if t >= 0 and t*t >= 5*B*B:
            return trace
        a = b + [Z(0)]

traces = {n: certify(n, row) for n, row in rows.items()}
samples = {lo, hi}
for depth, group in groupby(traces, key=lambda n: len(traces[n])-1):
    ns = list(group)
    print("first passing depth =", depth, "inclusive n range =", (ns[0], ns[-1]))
    samples.update((ns[0], ns[-1]))
for n in sorted(samples):
    print("n =", n, "(minimizing k, floor(10^6 min A/B)) from depth 0:",
          traces[n])
print("CERTIFIED", lo, hi, "seconds =", round(monotonic()-start, 1))
```
