```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations
from math import comb, factorial, prod

import numpy as np
from sympy import Matrix

n = 8

@cache
def parts(m, cap=8):
    if not m:
        return ((),)
    return tuple((a,) + b for a in range(min(m, cap), 0, -1)
                 for b in parts(m-a, a))

shapes = parts(n)
N = len(shapes)

def dominated(lam, mu):
    return all(sum(lam[:h]) <= sum(mu[:h]) for h in range(1, n+1))

@cache
def power_monom(rho, target):
    if not rho:
        return int(not target)
    ans = 0
    for j, b in enumerate(target):
        if b >= rho[0]:
            rem = list(target)
            rem[j] -= rho[0]
            ans += power_monom(rho[1:], tuple(sorted(filter(None, rem), reverse=True)))
    return ans

@cache
def kostka(lam, weight):
    if not weight:
        return int(not lam)
    ans = 0
    for sub in parts(sum(lam)-weight[-1]):
        if len(sub) <= len(lam) and all(
            lam[j] >= (sub[j] if j < len(sub) else 0)
                   >= (lam[j+1] if j+1 < len(lam) else 0)
            for j in range(len(lam))
        ):
            ans += kostka(sub, weight[:-1])
    return ans

M = Matrix([[power_monom(rho, w) for rho in shapes] for w in shapes])
K = Matrix([[kostka(lam, w) for lam in shapes] for w in shapes])
scale = factorial(n)

def int_matrix(mat):
    assert all(x.is_Integer for x in mat)
    return np.array([[int(x) for x in row] for row in mat.tolist()], dtype=object)

R = int_matrix(scale * M.inv())
S = int_matrix(K.inv() * M)  # S[lambda,rho] = [s_lambda]p_rho
perms = np.array(list(permutations(range(n))), dtype=np.int8)

def factors(exponents):
    f = [1]
    for e in exponents:
        f = [a-b for a,b in zip(f+[0]*e, [0]*e+f)]
    return f

def numerators(mu):
    cells = [(h,j) for h in reversed(range(len(mu))) for j in range(mu[h])]
    hooks = [(mu[h]-j-1, 1+sum(row > j for row in mu[h+1:])) for h,j in cells]
    A, T = map(sum, zip(*hooks))
    L = T-n
    H = np.zeros((N, A+1, L+1), dtype=np.int64)
    for z, w in enumerate(shapes):
        letters = np.repeat(np.arange(len(w), dtype=np.int8), w)[perms].T
        inv = np.zeros(scale, dtype=np.int16)
        maj = np.zeros_like(inv)
        for t, (h,j) in enumerate(cells):
            x = letters[t]
            below = letters[cells.index((h-1,j))] if h else None
            if h:
                maj += hooks[t][1] * (x > below)
            for jj in range(j+1, mu[h]):
                y = letters[cells.index((h,jj))]
                inv += ((x > y) ^ (x > below) ^ (y > below)) if h else (x > y)
        hist = np.bincount(inv*(L+1)+maj, minlength=(A+1)*(L+1))
        mult = prod(factorial(i) for i in w)
        assert not np.any(hist % mult)
        H[z] = (hist//mult).reshape(A+1, L+1)

    # (2.3), then (2.4): reverse maj and multiply p_rho by prod(1-t^r).
    hp = (R @ H.reshape(N,-1).astype(object)).reshape(N,A+1,L+1)
    E = np.zeros((N,A+1,T+1), dtype=object)  # scale * [p_rho]J
    for z, rho in enumerate(shapes):
        for i,b in enumerate(factors(rho)):
            if b:
                E[z,:,i:i+L+1] += b*hp[z,:,::-1]
    raw = (S @ E.reshape(N,-1)).reshape(N,A+1,T+1)
    assert not np.any(raw % scale)
    B = raw // scale

    # Independently certify the result by the triangularity and Gram
    # definitions, clearing a common t-denominator in (2.1).
    lower = [z for z,lam in enumerate(shapes) if lam != mu and dominated(lam,mu)]
    assert all(not np.any(B[z]) for z,lam in enumerate(shapes) if not dominated(lam,mu))
    lead = Counter({(0,0): 1})
    for a,i in hooks:
        old = lead.copy()
        for (u,v),b in old.items():
            lead[u+a,v+i] -= b
    assert all(B[shapes.index(mu),a,i] == lead[a,i]
               for a in range(A+1) for i in range(T+1))
    common = [r for r in range(1,n+1) for _ in range(n//r)]
    W = np.zeros((N,A+n+1,T+sum(common)-n+1), dtype=object)
    for z,rho in enumerate(shapes):
        tmp = np.zeros((A+n+1,T+1), dtype=object)
        for a,b in enumerate(factors(rho)):
            if b:
                tmp[a:a+A+1,:] += b*E[z]
        rem = common.copy()
        for r in rho:
            rem.remove(r)
        for i,b in enumerate(factors(rem)):
            if b:
                W[z,:,i:i+T+1] += b*tmp
    assert not np.any(S[lower,:] @ W.reshape(N,-1))
    return A,T,B

def delta(row):
    return [b-a for a,b in zip(row,row[1:])]

def newton(row):
    out = []
    while row:
        out.append(row[0])
        row = delta(row)
    return out

def mixed(triangle):
    out = []
    while triangle:
        out.append(newton(triangle[0]))
        triangle = [[b-a for a,b in zip(lo,hi)]
                    for lo,hi in zip(triangle,triangle[1:])]
    return out

for mu in [(4,3,1), (4,2,1,1)]:
    A,T,B = numerators(mu)
    stats = {}
    negative = []
    actual = []
    small = Counter()
    def record(kind, descriptor, values):
        st = stats.setdefault(kind, Counter())
        st["polynomials"] += 1
        st["identically_zero"] += int(not any(values))
        st["entries"] += len(values)
        st["zeros"] += values.count(0)
        st["negative"] += sum(x < 0 for x in values)
        st["sum"] += sum(values)
        st["max"] = max(st["max"], max(values))
        if min(values) < 0 and len(negative) < 12:
            negative.append((descriptor, values.index(min(values)), min(values)))

    for z,lam in enumerate(shapes):
        if not dominated(lam,mu):
            continue
        terms = [(a,i,int(B[z,a,i])) for a in range(A+1)
                 for i in range(T+1) if B[z,a,i]]
        ts = {i for a,i,b in terms}
        # Certify divisibility by (1-q)^8 for every specialization t=q^k.
        assert all(sum(b*comb(a,h)*comb(i,l) for a,i,b in terms) == 0
                   for h in range(n) for l in range(n-h))
        def coef(k,d):
            return sum(b*comb(d-a-k*i+7,7) for a,i,b in terms if a+k*i <= d)

        for k in range(1,A+1):
            poly = [0]*(A+k*T+1)
            for a,i,b in terms:
                poly[a+k*i] += b
            for _ in range(n):
                poly = list(accumulate(poly))
                assert poly.pop() == 0
            assert poly == poly[::-1]
            small["polynomials"] += 1
            small["identically_zero"] += int(not any(poly))
            small["entries"] += len(poly)
            small["positive"] += sum(c > 0 for c in poly)
            small["negative"] += sum(c < 0 for c in poly)
            if min(poly) < 0:
                actual.append((lam,k,poly.index(min(poly)),min(poly)))

        # The degree bound is Tk+A-8. Checking through j=T covers
        # the full degree range, without using reflection at its midpoint.
        for j in range(T+1):
            for r in range(A+1):
                row = [coef(k,j*k+r) for k in range(A+1,A+9)]
                record("start_present" if j in ts else "start_absent",
                       (lam,j,r), newton(row))
            grid = [[coef(A+2+u+v, j*(A+2+u+v)+A+1+v)
                     for v in range(8-u)] for u in range(8)]
            diffs = mixed(grid)
            record("gap", (lam,j), [x for row in diffs for x in row])
            if any(x < 0 for row in diffs for x in row):
                for u in range(24):
                    for v in range(24):
                        k = A+2+u+v
                        d = j*k+A+1+v
                        c = coef(k,d)
                        if c < 0 and len(actual) < 12:
                            actual.append((lam,k,d,c))
            if lam == (3,2,2,1) and j == 3:
                print("sample gap",mu,lam,j,"Newton rows indexed by p:",diffs)
    print("mu",mu,"A,T",A,T,"dominated",sum(dominated(l,mu) for l in shapes))
    for kind,st in sorted(stats.items()):
        print(kind,dict(st))
    print("small k",dict(small))
    print("negative difference examples",negative,"actual negative candidates",actual[:12])
```
