```python
from collections import Counter
from itertools import product
from math import comb, factorial, prod
from sympy import Matrix

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for l in range(lo, n + 1):
        for rest in partitions(n - l, l):
            yield (l,) + rest

def geom_div(a, l):
    a = a.copy()
    for i in range(l, len(a)):
        a[i] += a[i-l]
    return a

def shift_sum(a, terms):
    b = [0] * len(a)
    for shift, coeff in terms:
        for i in range(len(a) - shift):
            b[i+shift] += coeff * a[i]
    return b

def fixed(lam, eps, q, K):
    N = q*K
    unit = [1] + [0]*N
    if eps == 1:
        num = [0]*(N+1)
        for s in range(q):
            b = c = unit
            for l in lam:
                B = [(s*l, 1), ((q-s)*l, 1)]
                r = (-s) % q
                b = shift_sum(b, B)
                c = shift_sum(c, B + [(r*l, -1), ((r+1)*l, 1)])
            num = [v + x - y for v, x, y in zip(num, b, c)]
        for l in lam:
            num = geom_div(geom_div(num, l), q*l)
    else:
        num = unit
        for l in lam:
            num = geom_div(num, l)
            if l % 2 == 0:
                num = geom_div(shift_sum(num, [(0, 1), (q*l, 1)]), q*l)
    return num[::q]

def htrace(L, lam, eps):
    a = L.copy()
    for l in lam:
        a = shift_sum(a, [(0, 1), (l, -1)])
        a = shift_sum(a, [(0, 1), (l, -eps**l)])
    for i in range(1, len(a)):
        a[i] += eps*a[i-1]
    return a

def compositions(s, n):
    if n == 1:
        yield (s,)
    else:
        for x in range(s+1):
            for r in compositions(s-x, n-1):
                yield (x,) + r

def direct_fixed(lam, eps, q, k):
    # Represent the fiber class by z_n=0. Membership is intersection
    # of the intervals [-a_i-q*z_i, a_i-q*z_i] for a common shift.
    n = sum(lam)
    perm = []
    for l in lam:
        i = len(perm)
        perm.extend(list(range(i+1, i+l)) + [i])
    count = 0
    for a in compositions(q*k, n):
        if any(a[i] != a[j] for i, j in enumerate(perm)):
            continue
        bounds = [(x + a[-1])//q for x in a[:-1]]
        for v in product(*(range(-b, b+1) for b in bounds)):
            z = v + (0,)
            if any(eps*z[j]-z[i] != eps*z[perm[-1]] for i, j in enumerate(perm)):
                continue
            if max(-x-q*y for x,y in zip(a,z)) <= min(x-q*y for x,y in zip(a,z)):
                count += 1
    return count

def check_cells(n, q):
    # By symmetry take j=n and r positive signs among the other n-1.
    volume = 0
    for r in range(n):
        p = [1]*r + [-1]*(n-1-r)
        p.append(-sum(p))
        vertices = []
        for i, slope in enumerate(p):
            slack = [(0 if v else -1) - slope*v for v in (-1,0,1)]
            tight = [v for v, h in zip((-1,0,1), slack) if h == min(slack)]
            expected = {0, slope} if i < n-1 else {(slope > 0) - (slope < 0)}
            assert set(tight) == expected
            for v in tight:
                a = [q*int(i == j) for j in range(n-1)]
                z = [v*(int(i == j) - int(i == n-1)) for j in range(n-1)]
                vertices.append(Matrix(a+z))
        v0, *others = vertices
        det = abs(Matrix.hstack(*(v-v0 for v in others)).det())
        assert det == q**(n-1)
        volume += n*comb(n-1,r)*det
    return volume

for n in (3,5,7,9,11,13):
    summaries = []
    for q in range(2,n):
        K = 2*n
        D = 2*n-1 - (n+q-1)//q
        avg = [0]*(K+1)
        traces = {}
        for lam in partitions(n):
            mult = factorial(n)//prod(l**c * factorial(c) for l,c in Counter(lam).items())
            for eps in (1,-1):
                L = fixed(lam,eps,q,K)
                if n <= 5:
                    audit = 4 if n == 3 else 2
                    assert L[:audit+1] == [direct_fixed(lam,eps,q,k) for k in range(audit+1)]
                h = htrace(L,lam,eps)
                assert h[0] == 1 and not any(h[D+1:]), (n,q,lam,eps,h)
                if lam == (1,)*n and eps == 1:
                    identity = h[:D+1]
                for i,v in enumerate(h):
                    avg[i] += mult*v
                if n == 3:
                    traces[lam,eps] = h[:D+1]
        order = 2*factorial(n)
        assert all(v % order == 0 for v in avg)
        trivial = [v//order for v in avg[:D+1]]
        assert sum(identity) == n*(2*q)**(n-1)
        if n <= 5:
            assert sum(identity) == check_cells(n,q)
            print("n,q =", (n,q), "identity =", identity, "trivial =", trivial)
        if traces:
            print("all class traces:", traces)
        failures = [m for m in range(D+1) if identity[m] and trivial[m] == 0]
        if failures:
            print("CANDIDATE", n,q,failures, flush=True)
            for lam in partitions(n):
                print(lam, [[htrace(fixed(lam,e,q,K),lam,e)[m] for m in failures] for e in (1,-1)])
            raise SystemExit
        summaries.append((q,D,min(trivial[1:D]),trivial[D]))
    print("n =", n, "(q, degree, minimum interior-degree multiplicity, leading multiplicity):",
          summaries, flush=True)
```
