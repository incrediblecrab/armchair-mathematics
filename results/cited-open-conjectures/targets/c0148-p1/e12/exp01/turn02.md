```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial
from hashlib import sha256
from time import monotonic

def interval(mu, lam):
    L = len(lam)
    top = list(accumulate(mu + (0,)*L))
    bot = list(accumulate(lam))
    n = sum(lam)
    def visit(prefix, used, cap):
        i = len(prefix)
        if used == n:
            yield prefix
            return
        if i == L:
            return
        low = max(1, bot[i]-used, (n-used+L-i-1)//(L-i))
        for x in range(min(cap, top[i]-used, n-used), low-1, -1):
            yield from visit(prefix+(x,), used+x, x)
    return list(visit((), 0, n))

def numerator(mu, lam):
    n, L = sum(mu), len(lam)
    Q = sum(comb(v,2) for v in mu)
    T = sum((i+1)*v for i,v in enumerate(mu))
    W = Q+1
    # (2.5) on <=L letters, followed by the L-variable alternant.
    bound = factorial(L)*(2*L)**n
    bits = bound.bit_length()+1
    def sh(a,j):
        return bits*(a+W*j)
    diag = 1
    for i,w in enumerate(mu):
        for x in range(w):
            diag -= diag << sh(w-x-1, 1+sum(v>x for v in mu[i+1:]))
    mono = {mu:diag}
    iv = interval(mu,lam)
    assert iv[0] == mu and iv[-1] == lam
    sch = diag
    for eta in iv[1:]:
        ell = len(eta)
        M, H = Counter(), defaultdict(Counter)
        p, b = [0]*ell, [0]*ell
        def rec(i, mask, sg):
            if i < 0:
                beta = tuple(sorted((v for v in b if v),reverse=True))
                if beta in mono:
                    M[beta] += sg
                    for v,w in zip(b,p):
                        H[beta][v,ell-1-w] += sg
                return
            avail = mask & ~((1 << max(0,i-eta[i]))-1)
            while avail:
                bit = avail & -avail
                avail -= bit
                w = bit.bit_length()-1
                b[i], p[i] = eta[i]+w-i, w
                rec(i-1, mask-bit, -sg if ((bit-1)&~mask).bit_count()%2 else sg)
        rec(ell-1, (1<<ell)-1, 1)
        num = corr = 0
        for beta, h in H.items():
            mult, v = M[beta], mono[beta]
            corr += mult*v
            for i,w in enumerate(eta):
                h[w,ell-1-i] -= mult
            for (a,j),k in h.items():
                if k:
                    num += (k*v) << sh(a,j)
        pivot = sum((1 << sh(a,ell-1-i)) - (1 << sh(b,ell-1-i))
                    for i,(a,b) in enumerate(zip(mu+(0,)*ell,eta)))
        sch, rem = divmod(num,pivot)
        assert not rem
        mono[eta] = sch-corr
    base = 1 << bits
    z, e, b = sch, 0, {}
    while z:
        digit = z & (base-1)
        if digit > base//2:
            digit -= base
        if digit:
            assert abs(digit) <= bound
            j,a = divmod(e,W)
            assert j <= T
            b[j,n-a] = digit
        z, e = (z-digit) >> bits, e+1
    # From (2.1), simultaneous parameter inversion preserves P_mu;
    # then (1.1) determines the signed reciprocal symmetry of J_mu.
    assert all(b.get((T-j,2*n-Q-c),0) == (-1)**n*v for (j,c),v in b.items())
    return b, len(iv)

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

class Negative(Exception):
    pass

def certify(mu,lam,b):
    if not b:
        return {"identically_zero":True}
    n = sum(mu)
    A,B = min(c for j,c in b),max(c for j,c in b)
    J,K = min(j for j,c in b),max(j for j,c in b)
    D = B-A+2
    stats = Counter()
    grid = {}
    def profile(d):
        if d in grid:
            return grid[d]
        lo,hi = A+J*d,B+K*d
        v = [0]*(hi-lo+n+1)
        for (j,c),z in b.items():
            v[c+j*d-lo] += z
        for _ in range(n):
            v = list(accumulate(v))
        assert not any(v[-n:])
        if min(v)<0:
            i = next(i for i,x in enumerate(v) if x<0)
            m = lo+i
            exact = sum(z*comb(m-j*d-c+n-1,n-1)
                        for (j,c),z in b.items() if j*d+c<=m)
            assert exact == v[i]
            raise Negative((mu,lam,d,m,exact))
        if d >= D:
            grid[d] = lo,v
        return lo,v
    for d in range(1,D):
        lo,v = profile(d)
        stats["small_profiles"] += 1
        stats["vanishing_small_profiles"] += not any(v)
        if d==5:
            nz = [i for i,x in enumerate(v) if x]
            if nz:
                i=(nz[0]+nz[-1])//2
                print("d=5: support endpoints, midpoint m, coefficient:",
                      lo+nz[0], lo+nz[-1], lo+i, v[i], flush=True)
    for d in range(D,D+n):
        profile(d)
    def value(d,m):
        lo,v = profile(d)
        return v[m-lo]
    def check(v):
        stats["Newton_entries_tested"] += len(v)
        return min(v)>=0
    def line(f):
        for a in range(10):
            if check(differences([f(a+i) for i in range(n)])):
                stats["total_line_shifts"] += a
                return True
        return False
    failures = []
    for j in range(J,K+1):
        for c in range(A,B+1):
            stats["strips"] += 1
            if not line(lambda x:value(D+x,j*(D+x)+c)):
                failures.append(("strip",j,c))
    for j in range(J,K):
        stats["gaps"] += 1
        def f(s,r):
            d = D+s+r
            return value(d,j*d+B+1+s)
        for a in range(10):
            rows = [differences([f(a+i,a+k) for k in range(n-i)])
                    for i in range(n)]
            if all(check(differences([rows[i][k] for i in range(n-k)]))
                   for k in range(n)):
                stats["total_cone_shifts"] += a
                break
            if not line(lambda x:f(a,a+x)) or not line(lambda x:f(a+1+x,a)):
                failures.append(("gap boundary",j,a))
                break
        else:
            failures.append(("gap core",j))
    return (A,B,J,K,D),dict(stats),failures[:10],len(failures)

start = monotonic()
for mu,lam in [
    ((6,5,4,3),(5,4,4,3,2)),
    ((9,8,7,7),(8,7,6,5,5)),
    ((9,8,7,6,4),(8,7,6,5,4,4)),
    ((10,9,8,8),(8,8,7,6,6)),
]:
    if monotonic()-start > 190:
        break
    print("PAIR",mu,lam,"dominance interval size",len(interval(mu,lam)),flush=True)
    b,size = numerator(mu,lam)
    fingerprint = sha256(repr(sorted((j,c,v) for (j,c),v in b.items())).encode()).hexdigest()
    print("numerator: terms, L1, SHA256(sorted triples), elapsed:",
          len(b),sum(map(abs,b.values())),fingerprint,round(monotonic()-start,1),flush=True)
    try:
        result = certify(mu,lam,b)
    except Negative as e:
        print("NEGATIVE FULL COEFFICIENT",e.args[0],flush=True)
        break
    print("CERTIFICATE:",result,"elapsed",round(monotonic()-start,1),flush=True)
```
