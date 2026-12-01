```python
from math import comb, gcd, log
from functools import cache, reduce
from fractions import Fraction
import numpy as np

def add(out, p, k):
    for j, a in enumerate(p):
        out[j] += k*a

@cache
def T(k, aug, p):
    m = k if aug else k-1
    v = [0]*(len(p)+m//2)
    for j in range(m//2+1):
        a = (-1)**(k+1+j)*comb(m-j,j)
        for i,b in enumerate(p):
            v[i+j] += a*b
    return tuple(v)

@cache
def B(k):
    if not k:
        return (1,)
    p = [0]*(1+k//2)
    for i in range(k):
        add(p,T(k-i,True,B(i)),comb(k,i))
    return tuple(p)

@cache
def U(r,n):
    p = [0]*((r+1)//2)
    for i in range(r):
        add(p,T(r-i,False,B(i)),comb(n,i))
    return tuple(p)

@cache
def sat(c,h,j):
    q = c+j
    p = [0]*(1+q//2)
    for a in range(c):
        for b in range(j+1):
            add(p,T(q-a-b,True,B(a+b)),comb(h,a)*comb(j,b))
    for b in range(j):
        add(p,T(j-b,True,sat(c,h,b)),comb(j,b))
    return tuple(p)

@cache
def row(r,c,h,j):
    p = [0]*((r+1)//2)
    add(p,T(r-c-j,False,sat(c,h,j)),1)
    for a in range(c,r-j):
        add(p,T(r-a-j,False,B(a+j)),-comb(h,a))
    return tuple(p)

def vertex(r,c,s,b):
    h,o = c+1+s,r-c+b
    n = h+o
    N = comb(n,r-1)
    m = sum(comb(h,i)*comb(o,r-1-i) for i in range(c,r))
    p = [m*v for v in U(r,n)]
    for j in range(r-c):
        add(p,row(r,c,h,j),N*comb(o,j))
    return tuple(p)

def diffs(xs):
    while xs:
        yield xs[0]
        xs = [tuple(b-a for a,b in zip(u,v)) for u,v in zip(xs,xs[1:])]

def newton(r,c):
    D = 2*r-2
    table = [list(diffs([vertex(r,c,s,b) for b in range(D+1-s)]))
             for s in range(D+1)]
    return {(i,j):p for j in range(D+1) for i,p in enumerate(
        diffs([table[s][j] for s in range(D+1-j)])) if any(p)}

def numerator(p,t):
    a,b = t.as_integer_ratio()
    y,v = p[-1],1
    for z in reversed(p[:-1]):
        v *= b
        y = y*a+z*v
    return y

def solve(r):
    d = (r-1)//2
    vectors = {}
    raw = 0
    def put(p,strict,key):
        nonlocal raw
        if not any(p):
            assert not strict
            return
        raw += 1
        g = reduce(gcd,p)
        q = tuple(z//g for z in p)
        old = vectors.get(q)
        vectors[q] = (strict or (old is not None and old[0]),key if old is None else old[1])

    us = list(diffs([U(r,n) for n in range(r+1,2*r+1)]))
    for i,p in enumerate(us):
        put(p,i==0,("U",i))
    for c in range(1,r):
        ws = newton(r,c)
        s,b = 2*r+1,2*r+3
        v = [0]*(d+1)
        for (i,j),p in ws.items():
            put(p,i==j==0,(c,i,j))
            add(v,p,comb(s,i)*comb(b,j))
        assert tuple(v)==vertex(r,c,s,b)

    end_ok = all(min(p[0],p[-1])>=strict for p,(strict,key) in vectors.items())
    # Numerical anchor roots ONLY partition the proposal grid. Acceptance uses
    # integer signs on every Newton coefficient, positive at each base point.
    roots = sorted(np.roots(np.array(U(r,r+1)[::-1],dtype=float)).real)
    grid = sorted({-Fraction(m,64)*Fraction(2)**e
                   for e in range(-2*r-6,9) for m in range(64,128)})
    cuts, failures = [],[]
    for i,(l,h) in enumerate(zip(roots,roots[1:])):
        sg = (-1)**(d-i-1)
        mid = (log(-l)+log(-h))/2
        props = sorted((t for t in grid if l<float(t)<h),
                       key=lambda t: abs(log(-float(t))-mid))
        best,bt,bkey = len(vectors)+1,None,None
        for t in props:
            count,first = 0,None
            for p,(strict,key) in vectors.items():
                if sg*numerator(p,t)<strict:
                    count += 1
                    if first is None:
                        first = key
                    if count>=best:
                        break
            if count<best:
                best,bt,bkey = count,t,first
            if count==0:
                break
        if best:
            failures.append((i,best,str(bt),bkey))
        cuts.append(bt if best==0 else None)
    if end_ok and not failures:
        assert all(a<b for a,b in zip(cuts,cuts[1:])) and all(t<0 for t in cuts)
        assert all(sg*numerator(p,t)>=strict
                   for i,t in enumerate(cuts) for sg in [(-1)**(d-i-1)]
                   for p,(strict,key) in vectors.items())
    print("r",r,"nonzero/primitive",raw,len(vectors),"endpoints",end_ok,
          "all-n cuts",[str(t) if t else None for t in cuts],
          "remaining failures (gap,misses,best t,example coefficient)",failures,
          flush=True)

assert U(3,4)==(3,5)
for r in (13,9,11,3,4,5,6,7,8,10,12,14,15,16,17):
    solve(r)
    T.cache_clear()
    sat.cache_clear()
    row.cache_clear()
```
