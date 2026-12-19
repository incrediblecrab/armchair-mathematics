```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb

n = 15
seed = (7, 5, 3)
mu0 = (5, 4, 3, 2, 1)

def trim(p):
    return tuple(i for i in p if i)

def stat(p):
    return sum(i*v for i, v in enumerate(p))

def armsum(p):
    return sum(comb(v, 2) for v in p)

def interlaces(p, u):
    v = u + (0,) * max(0, len(p)-len(u))
    return len(u) <= len(p) and all(
        p[i] >= v[i] >= (p[i+1] if i+1 < len(p) else 0)
        for i in range(len(p)))

@cache
def strips(p):
    out = []
    for v in product(*(range(lo, hi+1) for lo, hi in zip(p[1:]+(0,), p))):
        r = sum(p)-sum(v)
        if not r:
            continue
        cols = {j for a, b in zip(p, v) for j in range(b+1, a+1)}
        # Q branching: ends of runs of added columns.
        phi = tuple(p.count(j) for j in cols if j+1 not in cols)
        assert all(phi)
        out.append((r, trim(v), phi))
    return out

@cache
def psi(p, u):
    assert interlaces(p, u)
    v = u + (0,)*(len(p)-len(u))
    cols = {j for a, b in zip(p, v) for j in range(b+1, a+1)}
    f = Counter()
    for i, (a, b) in enumerate(zip(p, v)):
        if a == b:
            continue
        for j in range(1, b+1):
            if j in cols:
                continue
            # b_u(s)/b_p(s), in the affected rows outside affected columns.
            lu = sum(x >= j for x in v[i+1:])
            lp = sum(x >= j for x in p[i+1:])
            f[b-j, lu+1] += 1
            f[b-j+1, lu] -= 1
            f[a-j, lp+1] += 1
            f[a-j+1, lp] -= 1
    return tuple((a, b, e) for (a, b), e in f.items() if e)

sources = [trim((n-b-c, b, c)) for c in range(n//3+1)
           for b in range(c, (n-c)//2+1)]
Qmax = max(armsum(p) for p in sources if len(p) == 3)

def extract(mu):
    # Evaluate q=B^(M+1), t=B in Z/2^L. Only the final A is
    # digit-decoded; rational intermediates need no coefficient bound.
    M = n+stat(mu)
    ell = len(mu)
    R = comb(ell, 2)
    U = (2*ell)**n * comb(stat(mu)+R, R) * 2**min(R, stat(mu))
    # (2.6) bounds the monomial l1 norm by (2*ell)^n. In Delta_t
    # the sum of transfer multiplicities is <=stat(mu), and each
    # active root contributes a polynomial with l1 norm <=2.
    width = ((2*U+1).bit_length()+7)//8
    w = 8*width
    stride = M+1
    digits = (Qmax+1)*stride
    L = w*digits
    mask = (1 << L)-1
    base = 1 << w
    def shift(v, s):
        return (v << s) & mask if s < L else 0
    def times(v, s):
        return (v-shift(v, s)) & mask
    def divide(v, s):
        assert s > 0
        while s < L:
            v = (v+shift(v, s)) & mask
            s *= 2
        return v
    def timespsi(v, outer, inner):
        for a, b, e in psi(outer, inner):
            s = (a*stride+b)*w
            op = times if e > 0 else divide
            for _ in range(abs(e)):
                v = op(v, s)
        return v

    @cache
    def geom(p, ex):
        # [x^ex] Q_p[(x_1+...+x_l)/(1-q);t].
        if not ex:
            assert not p
            return 1
        c = ex[-1]
        z = 0
        for r, u, phi in strips(p):
            if r > c:
                continue
            nex = ex[:-1]+((c-r,) if r<c else ())
            v = geom(u, nex)
            for m in phi:
                v = times(v, m*w)
            z += shift(v, (c-r)*stride*w)
        return divide(z & mask, c*stride*w)

    H, ans = {}, {}
    for c in range(n//3+1):
        two = {}
        for b in range((n-c)//2+1):
            a = n-c-b
            ab = trim((a, b))
            v = geom(mu, tuple(sorted(trim((a, b, c)), reverse=True)))
            # First extract [P_(a,b)(x,y) z^c].
            for pair, h in two.items():
                if interlaces(pair, (a,)):
                    v -= timespsi(h, pair, (a,))
            v &= mask
            two[ab] = v
            if b < c:
                continue
            p = trim((a, b, c))
            for prev, h in H.items():
                oldc = prev[2] if len(prev) == 3 else 0
                if oldc < c and interlaces(prev, ab):
                    v -= timespsi(h, prev, ab)
            H[p] = v & mask
            if c == 0:
                continue
            v = H[p]
            for i, row in enumerate(p):
                for j in range(1, row+1):
                    leg = sum(x >= j for x in p[i+1:])
                    v = times(v, ((row-j+1)*stride+leg)*w)
            raw = v.to_bytes(width*digits, 'little')
            A, carry = {}, 0
            for index in range(digits):
                s = int.from_bytes(raw[index*width:(index+1)*width], 'little')+carry
                carry = int(s >= base//2)
                s -= carry*base
                if s:
                    ij = divmod(index, stride)
                    assert ij[0] <= armsum(p) and abs(s) <= U
                    A[ij] = s
            ans[p] = A
    geom.cache_clear()
    return ans

def quotient(A, k):
    deg = max(k*i+j for i, j in A)
    v = [0]*(deg+1)
    for (i, j), a in A.items():
        v[k*i+j] += a
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop() == 0, "nonzero remainder at t=1"
    return v

def differences(values):
    while values:
        yield values[0]
        values = [b-a for a, b in zip(values, values[1:])]

def test(p, mu, A):
    dominated = all(sum(p[:i]) >= sum(mu[:i]) for i in range(1, len(mu)+1))
    assert bool(A) == dominated
    if not A:
        return None
    M = max(j for i, j in A)
    N = armsum(p)
    assert max(i for i, j in A) == N
    vs = {k: quotient(A, k) for k in range(1, max(n, M+n)+1)}
    def val(k, d):
        v = vs[k]
        return v[d] if d < len(v) else 0
    finite, newton = Counter(), Counter()
    neg, nd = [], []
    def sign(x):
        return (x>0)-(x<0)
    for k, v in vs.items():
        assert len(v)-1 == k*N+stat(mu) and v[-1] == 1
        lo = next(i for i, x in enumerate(v) if x)
        if k <= M:
            finite.update(sign(x) for x in v[lo:])
        neg.extend((k, d, x) for d, x in enumerate(v) if x<0)
    # Large k: all binomial summands have fixed activity in each
    # chamber; hence their sum has total degree at most n-1.
    for h in range(N+1):
        for s in range(M):
            vals = [val(k, h*k+s) for k in range(M+1, M+n+1)]
            for r, x in enumerate(differences(vals)):
                newton[sign(x)] += 1
                if x < 0:
                    nd.append((h, s, r, x))
        rows = [[val(M+1+x+y, h*(M+1+x+y)+M+x)
                 for y in range(n-x)] for x in range(n)]
        for r in range(n):
            for j, x in enumerate(differences(rows[0])):
                newton[sign(x)] += 1
                if x < 0:
                    nd.append((h, 'bulk', r, j, x))
            rows = [[b-a for a, b in zip(u, v)] for u, v in zip(rows, rows[1:])]
    if nd and not neg:
        for k in range(M+n+1, M+4*n+1):
            neg.extend((k, d, x) for d, x in enumerate(quotient(A, k)) if x < 0)
    if p == seed and mu == mu0:
        print("SEED bidegree, terms, negative terms:", (N,M), len(A),
              sum(x<0 for x in A.values()))
        lowq = min(i for i,j in A)
        print("SEED lowest q row:", lowq, sorted((j,v) for (i,j),v in A.items() if i==lowq))
        for k in (1,2,3,10):
            v = vs[k]
            lo = next(i for i,x in enumerate(v) if x)
            mid = (lo+len(v)-1)//2
            print("SEED k, support, endpoint coefficients, middle (d,C_d), C(1):",
                  k,(lo,len(v)-1),(v[lo],v[-1]),(mid,v[mid]),sum(v))
        print("SEED finite, Newton sign counts:", dict(finite),dict(newton))
    if nd or neg:
        print("REVIEW", p, mu, "actual negatives", neg[:5],
              "negative Newton differences", len(nd), nd[:3], flush=True)
    return finite, newton, len(nd), len(neg)

block0 = extract(mu0)
tot_f, tot_d = Counter(), Counter()
nz = uncert = negative = 0
for p in sorted(block0, key=lambda p:p != seed):
    result = test(p, mu0, block0[p])
    if result:
        f, d, u, v = result
        nz += 1
        tot_f.update(f)
        tot_d.update(d)
        uncert += bool(u)
        negative += v
print("TARGET", mu0, "three-row sources",len(block0),"nonzero",nz,
      "finite signs inside support",dict(tot_f),"Newton signs",dict(tot_d),
      "entries with negative differences",uncert,"actual negatives",negative)
```
