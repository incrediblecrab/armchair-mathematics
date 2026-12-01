```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
q, s = u + 2, v + 2
zero, one = R.zero, R.one

def subflat_counter(t):
    @cache
    def gaussian(n, k):
        if not 0 <= k <= n:
            return zero
        if k == 0 or k == n:
            return one
        return gaussian(n-1, k-1) + t**k * gaussian(n-1, k)

    @cache
    def count(i, I, e, E):
        if e > E:
            return zero
        B = gaussian(I, i)
        if E == 0:
            return B
        C = gaussian(I-1, i-1)
        return C if e else B-C
    return count

def compute(m, n, delete):
    left, right = subflat_counter(q), subflat_counter(s)
    types = [(i, j, e) for e in (0, 1)
             for i in range(e, m+e) for j in range(e, n+e)
             if not (delete and (i, j, e) == (1, 1, 1))]
    rank = lambda T: T[0]+T[1]-T[2]
    types.sort(key=rank)
    top = (m, n, 1)
    r = rank(top)
    F = {}
    for T in types:
        I, J, E = T
        h = rank(T)
        if h == 0:
            F[T] = [one]
            continue
        f = [zero]*(h+1)
        z = [zero]*(h+1)
        for (i, j, e), fw in F.items():
            d = h-(i+j-e)
            if d <= 0:
                continue
            N = left(i, I, e, E)*right(j, J, e, E)
            if not N:
                continue
            for k, a in enumerate(fw):
                term = (-1)**d * N * a
                for l in range(d+1):
                    f[k+l] -= term
                if T == top:
                    z[k+d] += term
        F[T] = f
        if T == top:
            H = [a+b for a, b in zip(f, z)]
    assert not H.pop() and H == H[::-1]
    d = r-1
    rem, G = H[:], []
    for k in range(d//2+1):
        a = rem[k]
        G.append(a)
        for j in range(d-2*k+1):
            rem[k+j] -= comb(d-2*k, j)*a
    assert not any(rem)
    expected = q**comb(m, 2)*s**comb(n, 2)
    if delete:
        expected -= q**comb(m-1, 2)*s**comb(n-1, 2)
    assert G[0] == expected
    while G and not G[-1]:
        G.pop()
    return len(types), G

def discriminant(G):
    if len(G) <= 2:
        return one
    if len(G) == 3:
        c, b, a = G
        return b*b-4*a*c
    d, c, b, a = G
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def value(p, Q, S):
    return sum(int(c)*(Q-2)**i*(S-2)**j for (i,j), c in p.items())

S = sp.Symbol("s")
for name, m, n, delete in [("point 2-sum",4,4,True),
                            ("parallel connection",3,4,False)]:
    size, G = compute(m, n, delete)
    D = discriminant(G)
    print(name, "types", size, "gamma degree", len(G)-1)
    print("G ascending at (2,2):", [value(p,2,2) for p in G])
    print("discriminant at (2,2):", value(D,2,2))
    def slice2(p):
        return sp.Poly(sum(int(c)*(S-2)**j for (i,j), c in p.items() if not i), S)
    print("G ascending at q=2:", [sp.factor(slice2(p).as_expr()) for p in G])
    D2 = slice2(D)
    print("q=2: all real discriminant roots (isolators, multiplicities):",
          D2.intervals(eps=sp.Rational(1,1000)))
    print("q=2: distinct discriminant roots on [2,infinity):",
          D2.count_roots(2,sp.oo))
    print("D(2+u,2+v): bidegree, support size, min coefficient, negative count:",
          (max(i for i,j in D),max(j for i,j in D)), len(D),
          min(D.values()), sum(c < 0 for c in D.values()))
    if min(D.values()) < 0:
        powers = [2**k for k in range(1,17)]
        hits = [(Q,T) for Q in powers for T in powers if value(D,Q,T)<0]
        print("negative discriminants on 16x16 dyadic grid:", len(hits))
        if hits:
            Q,T = hits[0]
            print("witness q,s,G,disc:", Q,T,[value(p,Q,T) for p in G],value(D,Q,T))
```
