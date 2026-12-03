```python
from functools import cache
from collections import Counter
from itertools import product
from math import factorial, prod
import sympy as sp

D = 61
t = sp.symbols("t")

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a, b, scale=1):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] += scale * x
    return trim(c)

def mul(a, b):
    if not a or not b:
        return ()
    c = [0] * min(D + 1, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:len(c)-i]):
                c[i+j] += x*y
    return trim(c)

def factors(a, exps):
    if not a:
        return ()
    c = list(a) + [0] * (D + 1 - len(a))
    for j, e in exps.items():
        for _ in range(max(0, e)):
            for i in range(D, j-1, -1):
                c[i] -= c[i-j]
        for _ in range(max(0, -e)):
            for i in range(j, D+1):
                c[i] += c[i-j]
    return trim(c)

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(min(n,bound),0,-1)
                 for p in parts(n-i,i))

@cache
def down(a, j):
    if j == 0:
        return frozenset((a,))
    out = set()
    for i, x in enumerate(a):
        if i+1 == len(a) or x > a[i+1]:
            g = a[:i] + ((x-1,) if x > 1 else ()) + a[i+1:]
            out.update(down(g,j-1))
    return frozenset(out)

@cache
def bfac(a):
    return Counter(s for m in Counter(a).values() for s in range(1,m+1))

@cache
def strip(a, g):
    if any(x > (g[i] if i < len(g) else 0) for i,x in enumerate(a[1:])):
        return ()
    e = Counter(g.count(x) for x in set(g) if g.count(x) > a.count(x))
    return factors((1,), e)

@cache
def mono(a, v, r):
    if not r:
        return (1,) if a == v else ()
    out = ()
    for g in down(a, r[-1]):
        if len(g) >= len(v) and all(x >= y for x,y in zip(g,v)):
            w = strip(a,g)
            if w:
                out = add(out, mul(w, mono(g,v,r[:-1])))
    return out

# M[r,s]=[m_s]p_r, so (M^T)^(-1) converts monomial coordinates to powers.
inv = {}
zsign = {}
for j in range(1,5):
    rows = parts(j,j)
    def entry(r,s):
        return sum(tuple(sum(x for x,b in zip(r,idx) if b == k)
                         for k in range(len(s))) == s
                   for idx in product(range(len(s)), repeat=len(r)))
    M = sp.Matrix([[entry(r,s) for s in rows] for r in rows])
    T = factorial(j) * M.T.inv()
    assert all(x.is_Integer for x in T)
    inv[j] = T.tolist()
    for r in rows:
        zsign[r] = (-1)**len(r) * prod(r) * prod(factorial(x) for x in Counter(r).values())

@cache
def skewpower(a,v):
    j = sum(a)-sum(v)
    vals = [mono(a,v,r) for r in parts(j,j)]
    out = []
    for row in inv[j]:
        w = ()
        for x,y in zip(row,vals):
            if x:
                w = add(w,y,int(x))
        out.append(w)
    return tuple(out)

# H_j(a,b)=[q^j] b_b G_ab. Plethystic negation gives (-1)^length(r).
@cache
def H(a,b,j):
    total = ()
    for v in down(a,j) & down(b,j):
        base = bfac(b).copy()
        base.subtract(bfac(v))
        for r,x,y in zip(parts(j,j),skewpower(a,v),skewpower(b,v)):
            if x and y:
                e = base.copy()
                e.subtract(r)
                total = add(total,factors(mul(x,y),e),zsign[r])
    den = factorial(j)**2
    assert all(x % den == 0 for x in total)
    return tuple(x//den for x in total)

@cache
def dist(a,b):
    return sum(a)-sum(map(min,a,b))

def run(m,b):
    L, U = (m,m,b), (m-1,m-2,b,2,1)
    n = sum(L)
    assert sum(U) == n and dist(L,U) == 3
    # Since L=(m,m,b), its dominance ideal is exactly the partitions with max <=m.
    near = {s: [a for a in parts(n,m) if a != L and dist(L,a) <= s]
            for s in (1,2,3)}

    @cache
    def B(r,beta):
        if r == 0:
            return (1,) if beta == L else ()
        if beta == L or dist(L,beta) > r:
            return ()
        v = H(L,beta,r)
        for s in range(1,r):
            for a in near[s]:
                if dist(a,beta) <= r-s:
                    x = B(s,a)
                    if x:
                        v = add(v,mul(x,H(a,beta,r-s)))
        return tuple(-x for x in v)

    assert all(not B(r,U) for r in range(3))
    c3, c4 = B(3,U), B(4,U)
    for i, length in enumerate(L):
        if length >= 2:
            leg1 = 1 + sum(x >= length-1 for x in L[i+1:])
            c4 = add(c4, ((0,)*leg1+c3)[:D+1], -1)
    F = [factors(c,bfac(L)) for c in (c3,c4)]
    print("m,b,n =",m,b,n,flush=True)
    for j,p in zip((3,4),F):
        print(f"  [q^{j}]F mod t^62 =",sp.factor(sum(x*t**i for i,x in enumerate(p))),flush=True)
    f3,f4 = [factors(p,{1:-n}) for p in F]
    f3 += (0,)*(D+1-len(f3))
    f4 += (0,)*(D+1-len(f4))
    for k in (11,19,31):
        vals = [f3[k+h]+f4[h] for h in range(k)]
        hmin = min(range(k),key=vals.__getitem__)
        neg = [(h,f3[k+h],f4[h],v) for h,v in enumerate(vals) if v < 0]
        print("  k,min,h_at_min,max,strict_increase,negative_f4_count =",
              k,min(vals),hmin,max(vals),all(x<y for x,y in zip(vals,vals[1:])),
              sum(x<0 for x in f4[:k]),"negative A:",neg,flush=True)
    B.cache_clear()

for m in (7,8,9):
    for b in (2,m-2):
        run(m,b)
```
