```python
from math import comb, factorial, gcd, prod
from functools import cache, lru_cache
from itertools import combinations, product
from fractions import Fraction
from time import monotonic

@cache
def f(n, t):
    return prod(n+1+h*(t-1) for h in range(1, n+1))

@lru_cache(maxsize=8192)
def column(r, j, t):
    a = [f(j+i, t) for i in range(r)]
    s = gcd(*a)
    return s, tuple(x//s for x in a)

def det_at(r, J, t):
    cols = [column(r, j, t) for j in J]
    A = [list(row) for s, row in cols]  # Transpose; same determinant.
    scale = prod(s for s, row in cols)
    prev = 1
    for i in range(r-1):
        p = next((p for p in range(i, r) if A[p][i]), None)
        if p is None:
            return 0
        if p != i:
            A[p], A[i] = A[i], A[p]
            scale = -scale
        pivot = A[i][i]
        tail = A[i][i+1:]
        for j in range(i+1, r):
            v = A[j][i]
            A[j][i+1:] = [(pivot*a-v*b)//prev for a,b in zip(A[j][i+1:], tail)]
        prev = pivot
    return scale*A[-1][-1]

def interpolate(values):
    newton = []
    fact = 1
    while values:
        q, rem = divmod(values[0], fact)
        assert not rem
        newton.append(q)
        fact *= len(newton)
        values = [b-a for a,b in zip(values, values[1:])]
    p = [newton[-1]]
    for i in range(len(newton)-2, -1, -1):
        p = [newton[i]-i*p[0]] + [x-i*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

@lru_cache(maxsize=32)
def triangle(D):
    d = D//2
    return [[comb(D-2*h, k-h) for k in range(h,d+1)] for h in range(d+1)]

def test(J):
    r = len(J)
    ns = [i+j for i,j in enumerate(J)]
    D, d = sum(ns), sum(ns)//2
    edge = prod(factorial(j) for j in J)*prod(b-a for a,b in combinations(J,2))
    F = interpolate([det_at(r,J,t) for t in range(D+1)])
    assert F[0] == edge and F == F[::-1]
    assert sum(x*(-1)**k for k,x in enumerate(F)) == det_minus_one(J)
    L = [1]
    for n in ns:
        for h in range(1,n+1):
            b = n+1-h
            L = [b*L[0]]+[h*x+b*y for x,y in zip(L,L[1:])]+[h*L[-1]]
    s = gcd(edge,L[0])
    H = [(L[0]//s)*x-(edge//s)*y for x,y in zip(F,L)]
    residual = H[:d+1]
    B = A = nb = nz = ng = 0
    worst = None
    for h,w in enumerate(triangle(D)):
        g = residual[h]
        term = g*w[-1]
        B += term
        A += abs(term)
        nb += B < 0
        nz += B == 0
        ng += g < 0
        if A and (worst is None or B*worst[1]<A*worst[0]):
            worst = (B,A,h)
        for u in range(1,len(w)):
            residual[h+u] -= g*w[u]
    assert B == H[d] and H[0] == 0
    k = 1
    for i in range(2,d+1):
        if F[i]*L[k] < F[k]*L[i]:
            k = i
    if nb or nz != 1 or min(H[1:d+1])<=0 or min(F)<=0:
        print("EXCEPTION",J,"negative prefixes",nb,"zero prefixes",nz,
              "first nonpositive interior H",
              next(((i,s*H[i]) for i in range(1,d+1) if H[i]<=0),None),
              "first nonpositive F",next(((i,F[i]) for i in range(d+1) if F[i]<=0),None),
              flush=True)
    b,a,j = worst
    return (D, nb, nz, ng, Fraction(b,a), j,
            Fraction(F[k]*L[0],edge*L[k]), k, min(F)>0, min(H[1:d+1])>0)

def det_minus_one(J):
    # At t=-1 odd-index entries vanish. Use the signed product from (8.4)
    # directly and fraction-free elimination without column normalization.
    r = len(J)
    a = [[prod(i+j+1-2*h for h in range(1,i+j+1)) for j in J] for i in range(r)]
    e = s = 1
    for i in range(r-1):
        p = next((p for p in range(i,r) if a[p][i]),None)
        if p is None:
            return 0
        if p != i:
            a[i],a[p] = a[p],a[i]
            s = -s
        t = a[i][i]
        for j in range(i+1,r):
            u = a[j][i]
            for k in range(i+1,r):
                a[j][k] = (t*a[j][k]-u*a[i][k])//e
        e = t
    return s*a[-1][-1]

def batch(tag, lists):
    start = monotonic()
    count = prefixes = positions = neg = zero = with_ng = positive = strict = 0
    worst = closest = None
    for J in lists:
        D,nb,nz,ng,q,j,ratio,k,p,h = test(J)
        count += 1
        prefixes += D//2+1
        positions += D+1
        neg += nb
        zero += nz
        with_ng += ng>0
        positive += p
        strict += h
        if worst is None or q<worst[0]:
            worst = (q,J,j)
        if closest is None or ratio<closest[0]:
            closest = (ratio,J,k)
    q,J,j = worst
    ratio,Jr,k = closest
    print(tag,dict(minors=count,prefixes=prefixes,monomials=positions,negative_B=neg,
                   zero_B=zero,minors_with_negative_g=with_ng,all_F_strict=positive,
                   all_interior_H_strict=strict,worst_prefix=(J,j,(10**12*q)//1),
                   closest_interior=(Jr,k,(10**12*ratio)//1),
                   seconds=round(monotonic()-start,2)),flush=True)
    if len(J)<=4:
        print("exact minimum prefix/absolute-mass ratio:",q,flush=True)

for r in (6,10,14,18):
    batch(("logged gap grid",r),
          (tuple(1+i+2*u*(i>=r//3)+2*v*(i>=2*r//3) for i in range(r))
           for u,v in product((0,1,3),repeat=2)))

for r in (3,4,5,6,7):
    batch(("independent block lengths, shift and gaps",r),
          (tuple(s+i+u*(i>=p)+v*(i>=q) for i in range(r))
           for p,q in combinations(range(1,r),2)
           for s,u,v in product((0,1,6),(1,2,6),(1,2,6))))
```
