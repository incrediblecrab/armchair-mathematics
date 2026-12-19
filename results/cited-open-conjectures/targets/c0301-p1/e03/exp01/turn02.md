```python
from functools import cache

def compositions(k, m):
    if m == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for tail in compositions(k - i, m - 1):
                yield (i,) + tail

# Row r=c-1 is interval length r; at left end a=-s its label is j=2-2s+r.
# Compare the entire boundary polynomial vector beta, before any infinite limit.
@cache
def transitions(H, h, s, fixed):
    d = len(h)
    L = [0] * (d + 2)
    out = []
    def visit(r, weight):
        if r < 0:
            out.append((tuple(L[1:d+1]), weight))
            return
        j = 2 - 2*s + r
        base = max(h[r] if r < d else 0, L[r+1])
        cap = H - base
        if fixed is not None and j <= 0:
            choices = (fixed[r],) if fixed[r] <= cap else ()
        else:
            if fixed is None and j <= 0:
                assert cap == 0, ("transfer incorrectly freed a boundary cell", H,h,s,r)
            choices = range(cap + 1)
        for x in choices:
            L[r] = base + x
            visit(r-1, weight + max(j, 0)*x)
    visit(d, 0)
    return tuple(out)

def advance(V, H, s, fixed, bits):
    W = {}
    for h, p in V.items():
        for g, w in transitions(H, h, s, fixed):
            W[g] = W.get(g, 0) + (p << (bits*w))
    return W

def check(v):
    n, k = len(v)-1, sum(v)
    d = 2*n-2
    # There are n(n-1) free cells with a<0. Each frequency is <=k.
    # Evaluation at q=2**bits is injective on the resulting counting polynomials.
    bits = ((k+1)**(n*(n-1))).bit_length()
    f = {(1,0): v[0], (n,d): v[n]}
    f.update({(i+1,2*i-1): v[i] for i in range(1,n)})

    # Direct: use the final bound k throughout and insert actual fixed cells.
    direct = {(0,)*d: 1}
    for s in range(n,0,-1):
        direct = advance(direct, k, s, tuple(f.get((s,r),0) for r in range(d+1)), bits)

    # Separately reconstruct the changing-bound transfer using (2.8), (2.39),
    # and adjunction of R-parts as in Lemma 2.12.
    H = v[n]
    # The two top fixed cells have the same left end, with lengths d and d-1.
    reduced = {(H+v[n-1],)*(d-1) + (H,): 1}
    H += v[n-1]
    for s in range(n-1,0,-1):
        R = 2*s-3 if s >= 2 else 0
        if s >= 2:
            assert all(h[R+1] == H for h in reduced)
        else:
            assert all(h[0] == H for h in reduced)
        W = advance(reduced, H, s, None, bits)
        # Lemma 2.12 requires lambda_H >= R+1 when H,R>0.
        if R > 0 and H > 0:
            assert all(g[R] == H for g in W), ("support exception",v,s)
        c = v[s-1]
        reduced = {tuple(x+c if r<R else x for r,x in enumerate(g)): p
                   for g,p in W.items()}
        H += c
    assert H == k and reduced == direct, ("boundary-vector discrepancy",v)
    return direct, bits

for n in range(2,6):
    count = states = 0
    for k in range(4):
        for v in compositions(k,n+1):
            V, bits = check(v)
            count += 1
            states += len(V)
            if v == (0,1,1):
                mask = (1 << bits)-1
                print("boundary (0,1,1), state -> {degree: coefficient}:",
                      {h: {r: (p >> (bits*r)) & mask
                           for r in range((p.bit_length()+bits-1)//bits)
                           if (p >> (bits*r)) & mask}
                       for h,p in sorted(V.items())})
    print("n =", n, "boundary vectors =", count, "nonzero state polynomials matched =", states)
    transitions.cache_clear()
```
