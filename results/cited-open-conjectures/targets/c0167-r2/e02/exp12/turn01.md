```python
from math import isqrt
from functools import lru_cache
from collections import Counter

B = 1 << 72

@lru_cache(None)
def weight(dprod):
    return isqrt(B*B // dprod)  # floor(B/sqrt(dprod)), exactly

def randic(k, a, b, m):
    d, h, j = k-1, k-1+b, k-1+a
    terms = [(a*b-m, h*j), (m, 2*h), (m, 2*j)]
    for v, deg in ((a, h), (b, j)):
        u = k-v
        terms += [(u*(u-1)//2, d*d), (v*(v-1)//2, deg*deg), (u*v, d*deg)]
    lo = hi = 0
    for count, prod in terms:
        if count:
            w = weight(prod)
            lo += count*w
            hi += count*(w + (w*w*prod != B*B))
    return lo, hi  # endpoints divided by B

def quotient(k, a, b, p, q, matching):
    # Marked, cut-but-unmarked, outside-cut on each side; then new vertices.
    sizes = [p, a-p, k-a, q, b-q, k-b, p if matching else p*q]
    ids = [i for i in range(7) if sizes[i]]
    def entry(i, j):
        if i == 6:
            return int(j in (0, 3))
        if j == 6:
            return (1 if matching else (q if i == 0 else p)) if i in (0, 3) else 0
        if i//3 == j//3:
            return sizes[j] - (i == j)
        if i%3 == 2 or j%3 == 2:
            return 0
        if i%3 == j%3 == 0:
            return sizes[j]-1 if matching else 0
        return sizes[j]
    return [[entry(i, j) for j in ids] for i in ids]

def above(Q, p, q, matching, x, den):
    # Count full-adjacency eigenvalues strictly above x/den.
    assert x > 0 and x % den
    n = len(Q)
    M = [[(x if i == j else 0)-den*Q[i][j] for j in range(n)] for i in range(n)]
    prev, neg = 1, 0
    for i in range(n):
        pivot = M[i][i]
        assert pivot  # noninteger rational cannot be a root of a monic integer minor polynomial
        neg += (pivot > 0) != (prev > 0)
        for r in range(i+1, n):
            h = M[r][i]
            for c in range(i+1, n):
                M[r][c] = (pivot*M[r][c]-h*M[i][c])//prev
        prev = pivot
    # Positive contrast roots: t(t+1)=q or p for rectangles;
    # t(t+2)=2 for the s-1 matched-pair contrasts.
    if matching:
        return neg + (p-1)*(x*(x+2*den) < 2*den*den)
    return (neg + (p-1)*(x*(x+den) < q*den*den)
                + (q-1)*(x*(x+den) < p*den*den))

def dims(v):
    return sorted({x for x in (1, 2, 3, 4, v//4, v//2, v-1, v) if 1 <= x <= v})

def cases(k, exhaustive):
    values = (lambda v: range(1, v+1)) if exhaustive else dims
    for a in values(k):
        for b in values(k):
            if a > b:
                continue
            for p in values(a):
                for q in values(b):
                    if a != b or p <= q:
                        yield a, b, p, q, False
        for s in values(a):
            if s >= 2:  # single subdivided edge already tested as a rectangle
                yield a, a, s, s, True

def down(x):
    return x - (x % B == 0)

def up(x):
    return x + (x % B == 0)

exceptions = []
for k in [*range(2, 17), 32, 128, 512, 2048, 8192]:
    # The single subdivided bridge has lambda_2=k-1 by interlacing
    # after deleting its midpoint. Compare every other shape to its exact gap.
    _, bridge_hi = randic(k, 1, 1, 1)
    gap_hi = bridge_hi - k*B
    stats = Counter()
    for a, b, p, q, matching in cases(k, k <= 16):
        m = p if matching else p*q
        lo, hi = randic(k, a, b, m)
        Q = quotient(k, a, b, p, q, matching)
        stats["matching" if matching else "rectangle"] += 1
        bridge = a == b == 1
        t = down(lo-B-(0 if bridge else gap_hi))
        if above(Q, p, q, matching, t, B) <= 1:
            continue
        stats["not_separated_from_bridge"] += 1
        if above(Q, p, q, matching, down(lo-B), B) <= 1:
            outcome = "positive gap"
        elif above(Q, p, q, matching, up(hi-B), B) >= 2:
            outcome = "CERTIFIED VIOLATION"
        else:
            outcome = "threshold unresolved"
        stats[outcome] += 1
        if len(exceptions) < 10 or outcome != "positive gap":
            exceptions.append((k,a,b,p,q,matching,outcome))
    print(k, dict(stats))
print("exceptions:", exceptions[:30])

# Compare shapes at identical R. Print exact lambda_2 brackets on a common grid.
for k, a, b in [(12,6,6), (12,5,8)]:
    lo, hi = randic(k,a,b,6)
    print("fixed m=6, (k,a,b) =", (k,a,b), "R enclosure numerators:", lo, hi, "den:", B)
    shapes = [(p,6//p,False) for p in (1,2,3,6)
              if p <= a and 6//p <= b and (a != b or p <= 6//p)]
    if a == b:
        shapes.append((6,6,True))
    for p,q,matching in shapes:
        Q = quotient(k,a,b,p,q,matching)
        D = 10**6
        l, r = 0, 2*k*D
        while r-l > 1:
            mid = (l+r)//2
            if above(Q,p,q,matching,2*mid+1,2*D) >= 2:
                l = mid
            else:
                r = mid
        print("matching" if matching else "rectangle", (p,q),
              "lambda2 in", (2*l+1,2*r+1), "/", 2*D)
```
