```python
from collections import Counter
from itertools import accumulate, permutations
from math import prod
from sympy import ZZ
from sympy.polys.rings import ring

R, q, t = ring("q,t", ZZ)
one, zero = R.one, R.zero

def parts(n, cap):
    if n == 0:
        yield ()
    for w in range(min(n, cap), 0, -1):
        for v in parts(n-w, w):
            yield (w,) + v

def dom(a, b):
    return all(sum(a[:r]) >= sum(b[:r]) for r in range(1, len(b)+1))

def cell(a):
    return prod((1-q**(w-j)*t**(1+sum(v >= j for v in a[i+1:]))
                 for i,w in enumerate(a) for j in range(1,w+1)), start=one)

def qzero(f):
    return R.from_dict({(0,j):c for (i,j),c in f.items() if not i})

def row(lam):
    n = sum(lam)
    ps = [p for p in parts(n,n) if dom(lam,p)]
    idx = {p:i for i,p in enumerate(ps)}
    delta = tuple(reversed(range(n)))
    padded = [p+(0,)*(n-len(p)) for p in ps]
    eig = [sum((q**x*t**y for x,y in zip(p,delta)),zero) for p in padded]
    us = [(u,(-1)**sum(x<y for i,x in enumerate(u) for y in u[i+1:]))
          for u in permutations(delta)]
    M, D = [], []
    for v,p in enumerate(padded):
        target = tuple(x+y for x,y in zip(p,delta))
        m, d = [0]*len(ps), [Counter() for _ in ps]
        for u,sign in us:
            if any(y>x for x,y in zip(target,u)):
                continue
            alpha = tuple(x-y for x,y in zip(target,u))
            h = idx.get(tuple(sorted(filter(None,alpha),reverse=True)))
            if h is not None:
                m[h] += sign
                for ij in zip(alpha,u):
                    d[h][ij] += sign
        d = [R.from_dict({ij:c for ij,c in z.items() if c}) for z in d]
        assert m[v] == 1 and d[v] == eig[v]
        assert not any(m[v+1:]) and not any(d[v+1:])
        M.append(m)
        D.append(d)

    H = []
    for h,eta in enumerate(ps):
        c = cell(eta)
        u = [zero]*len(ps)
        u[h] = c
        for v in range(h+1,len(ps)):
            if dom(eta,ps[v]):
                num = sum((u[j]*(D[v][j]-eig[h]*M[v][j])
                           for j in range(h,v) if u[j]),zero)
                u[v] = num.exquo(eig[h]-eig[v])
        if h == 0:
            J = u
        H.append([qzero(x).exquo(qzero(c)) for x in u])
    A = []
    for v in range(len(ps)):
        assert H[v][v] == one
        A.append(J[v]-sum((A[j]*H[j][v] for j in range(v)),zero))
    assert A[0] == cell(lam) and all(not qzero(f) for f in A[1:])
    return list(zip(ps[1:],A[1:]))

def quotient(f, k, n):
    a = [0]*(1+max(k*i+j for i,j in f))
    for (i,j),c in f.items():
        a[k*i+j] += int(c)
    for _ in range(n):
        a = list(accumulate(a))
        assert a.pop() == 0
    return a

def diffs(v):
    ans = []
    while v:
        ans.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return ans

for lam in [(3,2,1),(4,2,1),(4,3,1)]:
    n = sum(lam)
    totals, failures = Counter(), []
    least_positive = None
    def record(mu, location, c):
        global least_positive
        totals["Newton coefficients"] += 1
        if c < 0:
            totals["negative Newton coefficients"] += 1
            if len(failures) < 5:
                failures.append((mu,location,c))
        if c > 0:
            totals["positive Newton coefficients"] += 1
            least_positive = c if least_positive is None else min(least_positive,c)
    for mu,f in row(lam):
        assert f
        I, B = max(i for i,j in f), max(j for i,j in f)
        # k<=B is finite. For k>B, write d=h*k+r with 0<=r<k.
        # All i<h numerator layers contribute; no i>h layer contributes.
        # Layer h is cut at j<=r. Thus on each region below the binomial
        # coefficient formula is a polynomial of total degree <= n-1.
        qs = {k:quotient(f,k,n) for k in range(1,B+2+2*n)}
        for k in range(1,B+1):
            totals["small-k quotients"] += 1
            assert min(qs[k],default=0) >= 0, (lam,mu,k,"negative actual coefficient")
        def get(k,d):
            a = qs[k]
            return a[d] if d < len(a) else 0
        for h in range(I+1):
            for r in range(B):
                # r fixed, k=B+1+x, x>=0: binomial(x,a) basis.
                co = diffs([get(B+1+x,h*(B+1+x)+r) for x in range(n+1)])
                assert co[n] == 0
                totals["univariate regions"] += 1
                for a,c in enumerate(co[:n]):
                    record(mu,("fixed r",h,r,a),c)
            # r=B+x, k=B+1+x+y, x,y>=0: binomial(x,a)binomial(y,b).
            along_x = [diffs([get(B+1+x+y,h*(B+1+x+y)+B+x) for x in range(n+1)])
                       for y in range(n+1)]
            totals["bivariate regions"] += 1
            for a in range(n+1):
                for b,c in enumerate(diffs([v[a] for v in along_x])):
                    if a+b >= n:
                        assert c == 0
                    else:
                        record(mu,("free r",h,a,b),c)
    print(lam,dict(totals),"least positive",least_positive,
          "first negative Newton coefficients (not counterexamples)",failures,flush=True)
```
