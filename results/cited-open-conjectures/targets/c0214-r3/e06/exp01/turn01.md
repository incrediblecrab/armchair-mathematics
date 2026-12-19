```python
from fractions import Fraction as R
from functools import cache
from itertools import combinations, product
from math import comb, lcm

@cache
def C(n, d):
    return comb(n, d) if 0 <= d <= n else 0

def det(mat):
    a = [list(row) for row in mat]
    sign = prev = 1
    n = len(a)
    for i in range(n - 1):
        p = next((p for p in range(i, n) if a[p][i]), None)
        if p is None:
            return 0
        if p != i:
            a[i], a[p] = a[p], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            for h in range(i + 1, n):
                a[j][h] = (pivot*a[j][h] - a[j][i]*a[i][h]) // prev
        prev = pivot
    return sign*a[-1][-1]

def fixed(L, M, t):
    return [[C(b-a+t+j-i-1, b-a) for j, b in enumerate(L)]
            for i, a in enumerate(M)]

def free(L, z):
    return [C(b-1+z+j-len(L), b-1) for j, b in enumerate(L, 1)]

def paths(L, M, t):
    k = len(L)-len(M)
    rows = fixed(L, M, t)
    v = [free(L, z) for z in range(t+k-1)]
    return sum(det(rows + [v[z] for z in reversed(I)])
               for I in combinations(range(len(v)), k))

def chain_check(L, M, small_t=3):
    # A zeta transform raises row lengths from top to bottom. For each
    # comparable pair this gives exactly one route, including zero raises.
    s = len(L)
    low = M + (0,)*(s-len(M))
    states = []
    def visit(a):
        i = len(a)
        if i == s:
            states.append(a)
            return
        hi = min(L[i], max(0, a[-1]-1)) if i else L[0]
        for b in range(low[i], hi+1):
            visit(a+(b,))
    visit(())
    idx = {a:i for i,a in enumerate(states)}
    edges = [[] for _ in L]
    for j,a in enumerate(states):
        for i,b in enumerate(a):
            if b > low[i]:
                q = idx.get(a[:i]+(b-1,)+a[i+1:])
                if q is not None:
                    edges[i].append((j,q))
    def zeta(f):
        g = f[:]
        for row in edges:
            for j,q in row:
                g[j] += g[q]
        return g
    f = [1]+[0]*(len(states)-1)
    g = f[:]
    values = []
    for _ in range(small_t):
        g = zeta(g)
        values.append(g[-1])
    counts = []
    for _ in range(sum(L)-sum(M)):
        f = [a-b for a,b in zip(zeta(f), f)]
        counts.append(f[-1])
    slope = sum(R((-1)**i * c, i+1) for i,c in enumerate(counts))
    return values, slope, counts

@cache
def weights(D):
    # For deg h <= D, [t] sum_{x<t}h(x) = sum_n (-1)^n Delta^n h(0)/(n+1).
    den = lcm(*range(1, D+2))
    w = [0]*(D+1)
    for n in range(D+1):
        u = den//(n+1)
        for x in range(n+1):
            w[x] += C(n,x)*u
    return den, tuple((-1)**x*v for x,v in enumerate(w))

@cache
def pair_kernel(r, first, j, part):
    # x indexes extras starting at z=k-1. Prefixes use the hockey-stick sum.
    a,b = first-1,part-1
    A,B = a-r,b+j-r-1
    den,w = weights(a+b+1)
    p0,q0 = C(A,a+1),C(B,b+1)
    num = sum(v*(C(x+A,a)*(C(x+B,b+1)-q0)
                 - C(x+B,b)*(C(x+A,a+1)-p0)) for x,v in enumerate(w))
    return R(num,den)

def slope_parts(L, M, separate=False):
    r,s = len(M),len(L)
    baseline = R(1,L[0]*C(L[0]-1,r))
    # Index the fixed and base rows by their unit pivot column j (one-based).
    # If pivot h is omitted, its signed cofactor vector solves U v=(-1)^h e_h.
    # Solving for the sum of right-hand sides adds all omissions by linearity.
    U = {}
    for j in range(2,s+1):
        cut = M[j-2] if j <= r+1 else 1
        assert L[j-1] >= cut
        U[j] = [(ell,C(L[ell-1]-cut+ell-j,ell-j))
                for ell in range(j+1,s+1) if L[ell-1] >= cut]
    def solve(omitted):
        w = [0]*(s+1)
        for j in range(s,1,-1):
            w[j] = ((-1)**j if j in omitted else 0)-sum(c*w[h] for h,c in U[j])
        return sum((w[j]*pair_kernel(r,L[0],j,L[j-1])
                    for j in range(2,s+1) if w[j]),R(0))
    pivots = range(r+2,s+1)
    Q = solve(pivots)
    if separate:
        terms = [solve((j,)) for j in pivots]
        assert sum(terms) == Q
        a = L[0]-1
        den,w = weights(a)
        assert (-1)**r*R(sum(u*C(x+a-r,a) for x,u in enumerate(w)),den) == baseline
        return baseline,Q,terms
    return baseline,Q

for L,M,known in [
    ((13,11,9,7,5,2),(8,5,2,1),R(1,10010)),
    ((11,9,7,5,3,1),(3,),R(1,2772)),
    ((9,8,5,4,3),(6,5),None),
]:
    vals,sl,_ = chain_check(L,M)
    pv = [paths(L,M,t) for t in (1,2,3)]
    b,q,qs = slope_parts(L,M,True)
    print("check", L,M,"chain/path counts",vals,pv,"chain slope",sl,
          "one extra",b,"two extra by omitted pivot",*[str(v) for v in qs],flush=True)
    assert vals == pv and sl == b+q and (known is None or known == sl)

overall = None
for k in range(3,9):
    best = None
    signs = [0,0,0]
    max_cells = 0
    for r,p,m in product(range(1,5),range(3,7),range(3,7)):
        for drops in product((1,p),repeat=r+k-1):
            up = [m]
            for d in drops:
                up.append(up[-1]+d)
            L = tuple(reversed(up))
            M = tuple(v-p for v in L[:r])
            if M[-1] <= 0:
                continue
            b,q = slope_parts(L,M)
            ratio = q/b
            signs[1+(q>0)-(q<0)] += 1
            max_cells = max(max_cells,sum(L)-sum(M))
            info = (ratio,L,M,b,q,b+q)
            if best is None or info < best:
                best = info
            if ratio < -1:
                print("PATH HIT; checking strict chains:",info,flush=True)
                vals,sl,counts = chain_check(L,M,2)
                assert sl == b+q < 0
                print("CERTIFIED",L,M,"C_1 through C_d",counts,"slope",sl,flush=True)
                raise SystemExit
    if overall is None or best < overall:
        overall = best
    print("k",k,"Q negative/zero/positive",signs,"max cells",max_cells,
          "minimum Q/B, lambda, mu, B, Q, slope:",best,flush=True)
print("overall",overall,flush=True)
```
