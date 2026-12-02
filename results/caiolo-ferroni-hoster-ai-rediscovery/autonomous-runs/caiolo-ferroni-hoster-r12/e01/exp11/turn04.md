```python
from itertools import accumulate
from math import factorial
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def sturm(g, bits):
    unit = Z(1) << bits
    m = len(g) - 1

    def monic(p):
        return ([v*unit // p[-1] for v in p],
                [-((-v*unit) // p[-1]) for v in p])

    al, ah = monic(g)
    bl, bh = monic([i*g[i] for i in range(1, m+1)])
    if min(al + bl) <= 0:
        return None
    degrees = [m, m-1]
    while len(bl) > 1:
        # For monic a,b of consecutive degrees, -rem(a,b)=(t+q)b-a.
        ql, qh = al[-2]-bh[-2], ah[-2]-bl[-2]
        if ql < 0:
            return None
        lo, hi = [], []
        for j in range(len(bl)-1):
            l = ((ql*bl[j]) >> bits) + (bl[j-1] if j else 0) - ah[j]
            h = -((-qh*bh[j]) >> bits) + (bh[j-1] if j else 0) - al[j]
            if l <= 0:
                return None
            lo.append(l)
            hi.append(h)
        degrees.append(len(lo)-1)
        il = (unit*unit) // hi[-1]
        ih = -((-unit*unit) // lo[-1])
        al, ah = bl, bh
        bl = [(v*il) >> bits for v in lo[:-1]] + [unit]
        bh = [-((-v*ih) >> bits) for v in hi[:-1]] + [unit]
    return m, sum((a-b) % 2 for a,b in zip(degrees, degrees[1:])), 0

start = monotonic()
N = 640
C = [[Z(1)]]
for j in range(1, N+1):
    row = C[-1]
    C.append([Z(1)] + [a+b for a,b in zip(row, row[1:])] + [Z(1)])

# Independent construction from the chains in Theorem 4.1.
# c(n,k) is the sum of absolute Mobius numbers from a partition with
# n blocks to its k-block coarsenings (permutations with k cycles).
# Q_1=1; Q_n sums all chains whose starting flat is fixed, weighting
# each strict step n->k by |mu|*(x+...+x^(n-k-1)).
# L_n=sum_{k<n} c(n,k) Q_k, and P_n=Q_n+L_n.
Q = [None, [Z(1)]]
c = [Z(0), Z(1)]
last = 384
for n in range(2, N+1):
    c = [Z(0)] + [c[k-1] + ((n-1)*c[k] if k<n else 0)
                   for k in range(1,n+1)]
    L = [Z(0)] * n
    for k in range(1,n):
        s = c[k]
        for j,v in enumerate(Q[k]):
            L[j] += s*v
    # Q_k is symmetric in degree parameter k-1, including Q_1.
    # Thus (1-x)Q_n = x L_n(x) - x^(n-1)L_n(1/x).
    q = list(accumulate(a-b for a,b in zip([0]+L[:-1], reversed(L))))
    assert q == q[::-1] and q[-1] == 0
    Q.append(q)
    p = [a+b for a,b in zip(q[:-1], L[:-1])]
    assert p == p[::-1] and p[0] == factorial(n-1)
    if n < 384 and n not in (8,9,10):
        continue
    D = n-2
    g = []
    for j in range(D//2+1):
        g.append(p[j] - sum(v*C[D-2*i][j-i] for i,v in enumerate(g)))
    checks = {8: [5040,147518,416724,85680],
              9: [40320,2055688,10985234,7418160],
              10: [362880,31207080,285900390,424581660,56246400]}
    if n in checks:
        assert g == checks[n]
        continue
    assert min(g) > 0
    for bits in (8*n,16*n,32*n):
        result = sturm(g, bits)
        if result is not None:
            break
    if result is None:
        print("Unresolved at n =", n, "(not a root-count deficiency)", flush=True)
        break
    assert result == (D//2,D//2,0)
    last = n
    if n == 385 or n % 32 == 0:
        print("n, square-free degree, V(-inf), V(0):", n, *result,
              "seconds:", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 210:
        break
print("Last consecutive certified n:", last,
      "; chain-formula cross-checks at n=8,9,10 passed.")
```
