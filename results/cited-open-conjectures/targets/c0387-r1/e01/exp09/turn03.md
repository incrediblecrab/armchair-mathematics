```python
from itertools import accumulate
from math import comb
from operator import itemgetter, mul

# Reflexivity of 4P-1 gives s=n-3, so only k <= floor((n-3)/2)
# is needed. Extend the factor certificates beyond the previous n=128.
H = 384
F = {n: [] for n in range(7, H + 1)}
for k in range((H-3)//2 + 1):
    lengths = range(k+1, 0, -1)
    getters = [itemgetter(-a-1) for a in range(k+1)]
    p = [list(range(1, length+1)) for length in lengths]
    # p stores row-prefix sums of suffix counts. Its 0th row sum endpoint
    # after the n-th update counts length-n words preceded by a zero.
    for n in range(2, H+1):
        p = [list(accumulate(map(get, p[:length])))
             for get, length in zip(getters, lengths)]
        if n >= 7 and 2*k <= n-3:
            F[n].append(p[0][-1])
    if k in (64, 128, (H-3)//2):
        print("transfer completed through k =", k, flush=True)

C = [[comb(n,j) for j in range(n+1)] for n in range(H+2)]
def gamma(n):
    s = n-3
    L = F[n]
    assert len(L) == s//2+1
    w = [(-1)**j * v for j,v in enumerate(C[n+1])]
    g = []
    for i in range(len(L)):
        h_i = sum(map(mul, L[i::-1], w))
        g.append(h_i - sum(a*C[s-2*j][i-j] for j,a in enumerate(g)))
    return g

assert gamma(7) == [1,7,3] and gamma(8) == [1,14,19]
assert gamma(128)[1] == 2329656394758689636117

def rootcheck(g, n):
    r = len(g)-1
    coeffs = [g[::-1], g]
    scaled = [[c << 24 for c in cs] for cs in coeffs]
    memo = {}
    def sign(side, u, b):
        z = min(b, (u & -u).bit_length()-1)
        u, b = u >> z, b-z
        key = (side,u,b)
        if key in memo:
            return memo[key]
        cs = scaled[side]
        v = cs[0]
        for c in cs[1:]:
            v = c - ((u*v) >> b)
        # 0 <= u/2^b <= 1. Each rounding introduces <1 absolute
        # error in the scaled value; after r steps the error is <=r.
        if abs(v) <= r:
            cs = coeffs[side]
            v, shift = cs[0], 0
            for c in cs[1:]:
                shift += b
                v = (c << shift) - u*v
        sig = (v > 0) - (v < 0)
        memo[key] = -sig if side and r%2 else sig
        return memo[key]

    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    bounds = [max(1,2-min(exps)), max(1,2+max(exps))]
    for refine in range(5):
        sides = []
        for side, bound in enumerate(bounds):
            signs = [(-1)**r if side else 1]
            for h in range(bound,0,-1):
                scale = (h+2)**2
                depth = ((n-1)//scale).bit_length() + refine
                N = 1 << depth
                for u in range(N,2*N):
                    sig = sign(side,u,h+depth)
                    if sig:
                        signs.append(sig)
            sig = sign(side,1,0)
            if sig:
                signs.append(sig)
            sides.append(signs)
        seq = sides[0] + sides[1][::-1]
        changes = sum(a != b for a,b in zip(seq,seq[1:]))
        if changes == r:
            return r, refine
    return changes, None

roots = 0
positive = 0
missed = []
hist = {}
for n in range(129,H+1):
    g = gamma(n)
    if min(g) <= 0:
        print("nonpositive factor gamma", n, [(i,a) for i,a in enumerate(g) if a <= 0])
        continue
    positive += 1
    changes, refine = rootcheck(g,n)
    if refine is None:
        missed.append((n,changes,len(g)-1))
    else:
        roots += changes
        hist[refine] = hist.get(refine,0)+1
    if n in (160,192,256,320,H):
        print("n =", n, "gamma_1 =", g[1], "degree =", len(g)-1,
              "negative roots certified =", changes, "refinement =", refine, flush=True)
print("new positive factors:", positive, "new certified roots:", roots,
      "refinement histogram:", hist, "inconclusive:", missed)
```
