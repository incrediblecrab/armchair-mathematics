```python
from collections import defaultdict
from functools import cache
from math import comb

# Laurent polynomials use exponent -> integer coefficient.
one = {0: 1}
B = {-1: 1, 0: 2, 1: 1}  # (q-q^-1)^2/(q+q^-1-2)

def addmul(out, a, b, weight=1):
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += weight*x*y

def mul(a, b):
    out = defaultdict(int)
    addmul(out, a, b)
    return dict(out)

def runs(mask, r):
    i = 0
    while i < r:
        if not (mask >> i & 1):
            i += 1
            continue
        j = i + 1
        while j < r and mask >> j & 1:
            j += 1
        yield i, j
        i = j

# Single-run prediction, obtained by pairing left and right deletions.
@cache
def single(r):
    if r == 0:
        return one
    out = defaultdict(int)
    for s in range(r):
        for t in range(r-s):
            w = r-1-s-t + int(s > 0)
            if w:
                addmul(out, single(s), single(t), w)
    return mul(B, out)

# Independent check against the research log's skew-Schur operator.
# Cauchy-Binet applied to two skew Jacobi-Trudi determinants gives
# K_{lambda,nu}=det(sum_k h_{u-k}[1-q] h_{v-k}[q-1]).
def det(a):
    a = [row[:] for row in a]
    sign, prev = 1, 1
    for i in range(len(a)-1):
        p = next((p for p in range(i, len(a)) if a[p][i]), None)
        if p is None:
            return 0
        if p != i:
            a[p], a[i] = a[i], a[p]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                v = a[j][k]*pivot - a[j][i]*a[i][k]
                a[j][k], rem = divmod(v, prev)
                assert rem == 0
        prev = pivot
    return sign*a[-1][-1]

def logged_check(r, F):
    n, N = r*(r+1)//2, r+1
    shapes = {}
    for mask, f in enumerate(F):
        p = [0] + [(mask >> i) & 1 for i in range(r)] + [0]
        nu = [r-i+p[i]-p[i+1] for i in range(N)]
        if all(x >= y for x, y in zip(nu, nu[1:])):
            shapes[mask] = [nu[i]+N-1-i for i in range(N)]
        else:
            assert not f
    # After multiplying all normalized coefficients by q^(r-1), every
    # residual has degree <= 2n+2r-2: each skew Schur factor has degree
    # <= n. Vanishing at one more distinct integer certifies the identity.
    bound = 2*n+2*r-2
    for q in range(2, 2+bound+1):
        hminus = [1] + [1-q]*(2*r)
        hplus = [1] + [(q-1)*q**(i-1) for i in range(1, 2*r+1)]
        entry = [[sum(hminus[u-k]*hplus[v-k] for k in range(min(u,v)+1))
                  for v in range(2*r+1)] for u in range(2*r+1)]
        vals = {m: sum(x*q**(e+r-1) for e,x in F[m].items())
                for m in shapes}
        for m, U in shapes.items():
            if not m:
                continue
            rhs = 0
            for b, V in shapes.items():
                if b != m and (b & m) == b:
                    rhs += det([[entry[u][v] for v in V] for u in U])*vals[b]
            c = len(list(runs(m,r)))
            assert rhs == c*q**(r-1)*(q-1)**3*vals[m], (r,m,q)
    return len(shapes), bound+1

for r in range(2, 13):
    F = [one]
    valid = 1
    for mask in range(1, 1 << r):
        intervals = list(runs(mask, r))
        out = defaultdict(int)
        # From the Weyl-denominator-conjugated finite first operator.
        # Delete [i,j) inside one run [a,b); the two boundary pivots
        # and the j-i-1 internal pivots give the three summands below.
        for a,b in intervals:
            for i in range(a,b):
                for j in range(i+1,b+1):
                    prev = mask ^ (((1 << (j-i))-1) << i)
                    L = j-i-1
                    left, right = int(i>a), int(j<b)
                    for e,x in F[prev].items():
                        out[e-1] += (L+right)*x
                        out[e]   += (2*L+left+right)*x
                        out[e+1] += (L+left)*x
        c = len(intervals)
        assert all(x % c == 0 for x in out.values())
        f = {e:x//c for e,x in out.items() if x}
        pred = one
        for a,b in intervals:
            pred = mul(pred, single(b-a))
        assert f == pred, (r,mask)
        assert bool(f) == all(b-a >= 2 for a,b in intervals)
        valid += bool(f)
        F.append(f)
    if r <= 6:
        print("logged polynomial residual check (valid targets, evaluation points):",
              r, logged_check(r,F))
    A = comb(r+1,3)
    f = F[-1]
    assert set(f) == set(range(1-r,r)) and min(f.values()) > 0
    print("r, valid, shifted support, center, sum:",
          r, valid, (A+min(f), A+max(f)), f[0], sum(f.values()))
    if r <= 4:
        print("coefficients in increasing degree:", [f[e] for e in sorted(f)])
```
