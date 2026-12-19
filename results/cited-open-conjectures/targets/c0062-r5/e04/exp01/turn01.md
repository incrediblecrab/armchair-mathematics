```python
from functools import cache
from itertools import accumulate, combinations, islice
from math import comb
import numpy as np

def trim(p):
    i = len(p)
    while i and not p[i-1]:
        i -= 1
    return tuple(p[:i])

def add(p, q, sign=1):
    r = list(p) + [0] * max(0, len(q)-len(p))
    for j, x in enumerate(q):
        r[j] += sign*x
    return trim(r)

def mul(p, q):
    if not p or not q:
        return ()
    if p == (1,):
        return q
    if q == (1,):
        return p
    return tuple(np.convolve(np.array(p, dtype=object), np.array(q, dtype=object)).tolist())

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return ()
    if k == 0 or k == n:
        return (1,)
    return add(gaussian(n-1, k), (0,)*(n-k) + gaussian(n-1, k-1))

@cache
def factorial_t(n):
    return mul(factorial_t(n-1), (1,)*n) if n else (1,)

def external(n, m, v):
    c = (n-m, m-v, v, 0)
    f = (1,)
    for i in range(3):
        f = mul(f, factorial_t(c[i]-c[i+1]))
    return f

# A bivariate polynomial is a dict q-exponent -> tuple of t-coefficients.
def axpy(A, B, p, sign):
    for i, row in B.items():
        z = add(A.get(i, ()), mul(row, p), sign)
        if z:
            A[i] = z
        else:
            A.pop(i, None)

def hhl(h, M, wanted):
    widths = (2*h+3, h+3, h+2, h)  # lambda' in French notation, bottom first
    cells = [(r,c) for r,w in enumerate(widths) for c in range(w)]
    n, H = len(cells), sum(r*w for r,w in enumerate(widths))
    assert n == 5*h+8 and H == 6*h+7
    attack = np.array([[int((r == s and c < d) or (r == s+1 and c > d))
                        for s,d in cells] for r,c in cells], dtype=np.int64)
    stride = int(attack.sum()) + 1
    W = attack.copy()
    for i,(r,c) in enumerate(cells):
        if r:
            j = cells.index((r-1,c))
            leg = sum(w > c for w in widths[r+1:])
            W[i,j] -= widths[r]-1-c + stride*(leg+1)
    # Index = inv + stride*(H-maj), for H_lambda'[X;t,q].
    single = W.sum(axis=1)
    M[0,0] = {H:(1,)}
    for m in sorted({m for m,v in wanted if m}):
        vs = sorted(v for mm,v in wanted if mm == m and (m,v) not in M)
        if not vs:
            continue
        size = (H+1)*stride
        counts = {v:np.zeros(size, dtype=np.int64) for v in vs}
        assignments = {}
        for v in vs:
            assignments[v] = [
                [(i,j) for i in high for j in range(m) if j not in high]
                for high in combinations(range(m), v)
            ]
        it = combinations(range(n), m)
        while chunk := list(islice(it, 4096)):
            S = np.array(chunk, dtype=np.intp)
            base = H*stride + single[S].sum(axis=1)
            pair = {}
            for i in range(m):
                for j in range(m):
                    if i != j:
                        pair[i,j] = W[S[:,i], S[:,j]]
                        base -= pair[i,j]
            # Start with all non-1 entries equal. Restore just the 3>2 comparisons.
            for v in vs:
                for edges in assignments[v]:
                    idx = base.copy()
                    for edge in edges:
                        idx += pair[edge]
                    counts[v] += np.bincount(idx, minlength=size)
        for v, hist in counts.items():
            total = comb(n,m)*comb(m,v)
            assert total < 2**63 and int(hist.sum()) == total
            M[m,v] = {i:trim(row.tolist()) for i,row in
                      enumerate(hist.reshape(H+1,stride)) if row.any()}

# E[(m,v),(u,w)] = [P_{(n-u,u-w,w)'}] e_{n-m} e_{m-v} e_v.
@cache
def E(n,m,v,u,w):
    c1,c2 = n-m,m-v
    l1,l2,l3 = n-u,u-w,w
    ans = ()
    for d2 in range(c2+1):
        d1 = c1+c2-d2
        if not l1 >= d1 >= l2 >= d2 >= l3:
            continue
        a = gaussian(d1-d2, d1-c1)
        b = gaussian(l1-l2, l1-d1)
        c = gaussian(l2-l3, l2-d2)
        ans = add(ans, mul(a,mul(b,c)))
    return ans

def invert(n,M,X):
    for m,v in sorted(M):
        if (m,v) in X:
            continue
        row = dict(M[m,v])
        for (u,w), old in X.items():
            if u <= m and w <= v:
                p = E(n,m,v,u,w)
                if p:
                    axpy(row,old,p,-1)
        assert E(n,m,v,m,v) == (1,)
        X[m,v] = row

def quotient(A, r, k):
    L = max(i*k+len(row) for i,row in A.items())
    z = [0]*L
    for i,row in A.items():
        off = i*k
        for j,x in enumerate(row):
            z[off+j] += x
    for _ in range(r):
        z = list(accumulate(z))
        assert not z[-1], ("inexact division", r,k)
        z.pop()
    return z

def support(p):
    return next(i for i,x in enumerate(p) if x), max(i for i,x in enumerate(p) if x)

def controls(h,M,X):
    n,H = 5*h+8,6*h+7
    lows = {2:(13,11,9),3:(19,16,14),4:(25,22,19)}[h]
    for m in (0,2,3,4):
        # Independent inverse from (7.2), using F_j = G_j-G_{j+1}.
        G = []
        for j in range(m+1):
            i = m-j
            G.append((0,)*(i*(i+1)//2) +
                     tuple((-1)**i*x for x in gaussian(n-2*m+i,i)))
        G.append(())
        rhs = {}
        for j in range(m+1):
            axpy(rhs,M[j,0],add(G[j],G[j+1],-1),1)
        assert rhs == X[m,0]
        for k in (2,3):
            red = quotient(X[m,0],m,k)
            assert min(red) >= 0
            C = mul(external(n,m,0),trim(red))
            lo,hi = support(C)
            if m:
                assert lo == k*lows[m-2]
                assert hi == k*H + comb(n-m,2)+comb(m,2)
            else:
                assert C == (0,)*(k*H) + factorial_t(n)
            assert C[lo] == C[hi] == 1 and min(C[lo:hi+1]) > 0
    print("two-column controls passed:", h, lows, flush=True)

def chamber(A,r):
    D = max(len(row)-1 for row in A.values())
    H = max(A)
    counts = [0,0,0]  # positive, zero, negative Newton coefficients
    small_pos = 0
    witness = None
    def inspect(k,p):
        nonlocal witness
        if witness is None and min(p) < 0:
            d = next(i for i,x in enumerate(p) if x < 0)
            witness = (k,d,p[d])
    for k in range(1,D+1):
        p = quotient(A,r,k)
        inspect(k,p)
        small_pos += sum(x > 0 for x in p)
    # r distinct exact divisions also prove all-k divisibility: the i-th
    # derivative at 1 is polynomial in k of degree <= i, for i < r.
    K = D+1
    samples = [quotient(A,r,K+i) for i in range(r)]
    for i,p in enumerate(samples):
        inspect(K+i,p)
    def get(i,j,s):
        d = j*(K+i)+s
        p = samples[i]
        return p[d] if d < len(p) else 0
    def differences(col):
        while col:
            z = col[0]
            counts[0 if z>0 else 1 if z==0 else 2] += 1
            col = [b-a for a,b in zip(col,col[1:])]
    for j in range(H+1):
        for s in range(D):
            differences([get(i,j,s) for i in range(r)])
        # x=s-D, y=k-s-1.  Grid entries of total order < r suffice.
        grid = [[get(x+y,j,D+x) for y in range(r-x)] for x in range(r)]
        while grid:
            differences([row[0] for row in grid])
            grid = [[b-a for a,b in zip(row,row[1:])] for row in grid[:-1]]
    if counts[2] and witness is None:
        for i in (r,2*r,4*r,8*r,16*r,32*r):
            inspect(K+i,quotient(A,r,K+i))
    return D,small_pos,tuple(counts),witness

Ms, Xs = {}, {}
for h in (2,3,4):
    n = 5*h+8
    M,X = {},{}
    hhl(h,M,[(m,0) for m in range(5)])
    invert(n,M,X)
    controls(h,M,X)
    Ms[h],Xs[h] = M,X

for h in (2,3,4):
    n = 5*h+8
    M,X = Ms[h],Xs[h]
    hhl(h,M,[(m,v) for m in range(7) for v in range(min(2,m//2)+1)])
    invert(n,M,X)
    for a,b in ((1,1),(1,2),(2,1),(2,2)):
        m,v = 2*a+b,a
        R = X[m,v]
        F = external(n,m,v)
        # Q_mu's scalar factor is (1-t)^{n-m} F, so C = F R(t^k,t)/(1-t)^m.
        info = []
        for k in (2,3):
            C = mul(F,trim(quotient(R,m,k)))
            lo,hi = support(C)
            mid = (lo+hi)//2
            info.append((k,lo,hi,C[lo],C[hi],mid,C[mid],
                         sum(x<=0 for x in C[lo:hi+1])))
        ans = chamber(R,m)
        print("h,a,b", (h,a,b), "reduced D,small-positive,Newton(+0-),witness", ans,
              "k,lo,hi,endpoints,mid,value,gaps-or-negatives",info, flush=True)
        if ans[2][2] or ans[3] is not None:
            B = mul(F,tuple((-1)**j*comb(n-m,j) for j in range(n-m+1)))
            full = {i:mul(row,B) for i,row in R.items()}
            actual = chamber(full,n)
            print("FULL h,a,b", (h,a,b), "D,small-positive,Newton(+0-),witness",
                  actual, flush=True)
```

