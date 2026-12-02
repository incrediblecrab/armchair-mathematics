```python
from math import comb
from itertools import accumulate
from collections import Counter

# Eliminate F*(0,E) between Propositions 4.6 and 4.7.
# A proper subflat of rank h contributes its F* times
# (-1)^(r-h+1) [r-h]_x to H*, or times (-1)^(r-h+1) [r-h+1]_x to F*.
def assemble(rank, terms, augmented):
    degree = rank - 1 + augmented
    diff = [0] * (degree + 2)
    for count, f in terms:
        gap = rank - (len(f) - 1)
        assert gap > 0
        weight = count if gap % 2 else -count
        width = gap + augmented
        for j, a in enumerate(f):
            v = weight * a
            diff[j] += v
            diff[j + width] -= v
    p = list(accumulate(diff))
    assert p.pop() == 0 and p == p[::-1]
    return p

def gamma(p):
    n = len(p) - 1
    g = []
    for i in range(n // 2 + 1):
        g.append(p[i] - sum(c * comb(n - 2*j, i-j) for j, c in enumerate(g)))
    return g

def dyadic_value(p, m, e):
    # Sign-preserving integer evaluation at -m * 2^e.
    v = p[-1]
    if e >= 0:
        t = -(m << e)
        for a in reversed(p[:-1]):
            v = v*t + a
    else:
        shift = 0
        for a in reversed(p[:-1]):
            shift -= e
            v = (a << shift) - m*v
    return v

def separators(a, b, r):
    d = len(a) - 1
    assert len(b) == d+1 and min(a[0], b[0], a[-1], b[-1]) > 0
    for level in range(8):
        scale = 1 << level
        signs = -1
        hits = []
        for exponent in range(-r-3, 2*r.bit_length()+6):
            for m in range(scale, 2*scale):
                e = exponent - level
                if signs*dyadic_value(a,m,e) > 0 and signs*dyadic_value(b,m,e) > 0:
                    hits.append((m,e))
                    if len(hits) == d-1:
                        return level, hits
                    signs = -signs
    return None

limit = 128
B = [[1]]        # F* of the Boolean lower interval on i points
L = [None]       # F* below a union of i whole legs, rank i+1
A = [1]          # ordinary Eulerian polynomial
hist = Counter()
physical_only = []
for r in range(1, limit+1):
    A = [(j+1)*(A[j] if j < len(A) else 0)
         + (r-j)*(A[j-1] if j else 0) for j in range(r)]
    B.append(assemble(r, [(comb(r,i), B[i]) for i in range(r)], 1))
    L.append(assemble(r+1,
        [(comb(r,i)*2**i, B[i]) for i in range(r+1)] +
        [(comb(r,i), L[i]) for i in range(1,r)], 1))
    if r < 9:
        continue

    N = 1 << (r-1)
    T = assemble(r-1, [(comb(r,i), B[i]) for i in range(r-1)], 1)
    H0 = assemble(r,
        [(comb(r,i)*2**i, B[i]) for i in range(r-1)] +
        [(comb(r,i), L[i]) for i in range(1,r-1)] + [(N,T)], 0)
    # A relaxation exchanges one truncated Boolean coatom for r Boolean ones.
    delta = [r*b-t for b,t in zip(B[r-1],T)]
    assert delta == A and H0[0] == (r-1)*(N-1)
    g, step = gamma(H0), gamma(delta)
    if r == 9:
        assert g == [2040,476193,6856146,13246101,2023680]
        assert step == [1,494,11616,34304,7936]

    # Try the stronger ray G0 + k*step (all real k >= 0) before the
    # physical segment. Strict alternating signs certify distinct roots.
    cert = separators(g, step, r)
    if cert is None:
        cert = separators(g, [a+N*b for a,b in zip(g,step)], r)
        if cert:
            physical_only.append(r)
    if cert is None:
        print("No grid certificate; not a counterexample: rank", r, flush=True)
        break
    level, hits = cert
    hist[level] += 1
    if r in (9,13,16,32,64,96,128):
        print("rank", r, "negative gamma roots", len(g)-1,
              "mesh level", level, "first/last separator (-m*2^e)",
              hits[0], hits[-1], flush=True)
else:
    print("All ranks 9 through", limit, "certified; physical-segment-only ranks:",
          physical_only, "mesh-level histogram:", sorted(hist.items()),
          "admissible integer (r,k) pairs:", sum(2**(r-1)+1 for r in range(9,limit+1)))
```
