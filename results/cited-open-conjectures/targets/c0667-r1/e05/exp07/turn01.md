```python
from math import isqrt
from fractions import Fraction

# d is the number of bridge edges; sites are numbered 0,...,d.
# Count adjacency eigenvalues strictly above m/2^b by exact inertia.
def above(d, k, arms, m, b):
    assert m > 0
    if arms:
        assert m > (2 << b)  # all eliminated pendant-path blocks are positive definite
    shift = 2*b
    Q = 1 << shift
    hub = (m*m - k*Q, m)
    site = {0: hub, d: hub}
    for u, j in arms:
        a, c = 1, m
        for _ in range(j):
            a, c = c, m*c - (a << shift)
        site[u] = (c, a)
    # A_i/B_i is the scaled diagonal after eliminating the branches.
    # D_i = A_i D_{i-1} - Q B_i B_{i-1} D_{i-2}.
    prev, cur, oldB, sign, changes = 0, 1, 1, 1, 0
    for i in range(d+1):
        A, B = site.get(i, (m, 1))
        nxt = A*cur - ((B*oldB*prev) << shift)
        if nxt:
            s = 1 if nxt > 0 else -1
            changes += s != sign
            sign = s
        prev, cur, oldB = cur, nxt, B
    return changes

def gap(d, k, arms=()):
    D = (k-1)**(d-1)
    b = (D.bit_length()+1)//2 + 64
    S = 1 << b
    c = isqrt((k*S)**2 // (k-1))
    w = isqrt(S*S // D) + 2
    def N(m):
        return above(d, k, arms, m, b)
    while True:
        lo, hi = max(1, c-w), c+w+1
        if N(lo) >= 2 and N(hi) == 0:
            break
        w *= 2
    def isolate(rank):
        a, z = lo, hi
        while z-a > 1:
            t = (a+z)//2
            if N(t) >= rank:
                a = t
            else:
                z = t
        return a, z
    a, A = isolate(1)
    e, E = isolate(2)
    return Fraction(a-E, S), Fraction(A-e, S)

def best_comet(n):
    K = range(3, (n-2)//2+1)
    h = max(K, key=lambda k: (k-1)**(n-2*k-2))
    bounds = {h: gap(n-2*h-1, h)}
    U = bounds[h][1]
    assert U*n*n < 1  # k=0,1 are paths; k=2 also has gap > 1/n^2 (paper, Lemma 5.1).
    b = U.denominator.bit_length()+2
    S = 1 << b
    w = int(U*S/2)+1
    for k in K:
        if k == h:
            continue
        d = n-2*k-1
        c = isqrt((k*S)**2 // (k-1))
        # If both points are between the two roots, this comet loses.
        if above(d,k,(),c-w,b) == above(d,k,(),c+w,b) == 1:
            continue
        bounds[k] = gap(d,k)
    k = min(bounds, key=lambda t: bounds[t][1])
    assert all(bounds[k][1] < v[0] for t,v in bounds.items() if t != k)
    return k, bounds[k]

def ratio(I, J):
    return I[0]/J[1], I[1]/J[0]

def scaled(I, scale):
    return (I[0]*scale).__floor__(), (I[1]*scale).__ceil__()

for n in (36, 38, 40, 44, 52, 68, 100, 148, 198):
    winner, G = best_comet(n)
    d1, d2 = n-18, n-15
    A = gap(d1, 7, ((d1//2-1,1),(d1//2+1,2)))
    B = gap(d2, 6, (((d2-5)//2,1),((d2+3)//2,1)))
    if n == 36:
        print("n=36 exact enclosing integer pairs; scale=2^72",
              "winning comet", scaled(G, 2**72),
              "length stagger", scaled(A, 2**72),
              "site stagger", scaled(B, 2**72))
    print("n", n, "winning k", winner, "ratios scaled by 10^6:",
          "length", scaled(ratio(A,G),10**6),
          "site", scaled(ratio(B,G),10**6), flush=True)
```
