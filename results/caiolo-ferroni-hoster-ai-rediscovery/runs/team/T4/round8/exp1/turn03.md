```python
from functools import cache
from math import comb, prod
from fractions import Fraction

q = 25
core = (0, 7, 1)
empty = (0, 0, 1)

def dim(T):
    return T[0] + T[1]

def exact(a, b):
    c, r = divmod(a, b)
    assert r == 0
    return c

@cache
def gaussian(n, j):
    return exact(prod(q**(n-i)-1 for i in range(j)),
                 prod(q**(j-i)-1 for i in range(j)))

@cache
def orth(d, e):
    if d == 0:
        assert e == 1
        return 1
    h = d//2
    if d % 2:
        return 2*q**(h*h)*prod(q**(2*i)-1 for i in range(1,h+1))
    return 2*q**(h*(h-1))*(q**h-e)*prod(q**(2*i)-1 for i in range(1,h))

@cache
def singular_spaces(D, E, s):
    num = den = 1
    for i in range(s):
        d = D-2*i
        zeros = q**(d-1) + (0 if d%2 else E*(q-1)*q**(d//2-1))
        num *= zeros-1
        den *= q**(s-i)-1
    return exact(num,den)

@cache
def contained(T, U):
    # First intersect U with the ambient radical. Count its projection
    # by its own radical and a nondegenerate orthogonal-group orbit.
    R,D,E = T
    r,d,e = U
    result = 0
    for h in range(min(r,R)+1):
        s = r-h
        c = D-2*s-d
        if c<0 or (c==0 and E!=e):
            continue
        isot = singular_spaces(D,E,s)
        if not isot:
            continue
        nondeg = exact(orth(D-2*s,E),orth(d,e)*orth(c,E*e))
        result += gaussian(R,h)*q**((R-h)*(s+d))*isot*nondeg
    return result

types = [(j-d,d,e) for j in range(8) for d in range(j+1)
         for e in ((1,-1) if d else (1,))]
for T in types:
    for j in range(dim(T)+1):
        assert sum(contained(T,U) for U in types if dim(U)==j) == gaussian(dim(T),j)

flats = [U for U in types if dim(U)<=6 and contained(core,U)
         and (U[1]==0 or U[1]>=3 or (U[1:]==(2,1)))]

def chow(n,k):
    ordinary = [(U,b) for U in flats for b in range(min(n,6-dim(U))+1)]
    def total(s):
        U,b = s
        return contained(core,U)*comb(n,b) - (7*k if U==empty and b==6 else 0)
    assert all(total(s)>=0 for s in ordinary)
    ordinary = sorted((s for s in ordinary if total(s)), key=lambda s: dim(s[0])+s[1])
    rank = [dim(U)+b for U,b in ordinary] + ([6] if k else []) + [7]
    top = len(rank)-1
    Z = [[0]*(top+1) for _ in rank]
    for j,(T,b) in enumerate(ordinary):
        for i,(U,h) in enumerate(ordinary[:j+1]):
            if h<=b:
                Z[i][j] = contained(T,U)*comb(b,h)
        Z[j][top] = total((T,b))
        if k and T==empty and b<=5:
            Z[j][top-1] = comb(7,b)
    if k:
        Z[top-1][top-1],Z[top-1][top] = 1,k
    Z[top][top] = 1

    # Inverse of the type-containment matrix aggregates interval Mobius
    # numbers per fixed upper flat; group Theorem 4.1 by penultimate flat.
    M = [[0]*(top+1) for _ in rank]
    H = []
    for j in range(top+1):
        assert Z[j][j]==1
        M[j][j] = 1
        pred = [h for h in range(j) if Z[h][j]]
        for i in range(j):
            M[i][j] = -sum(M[i][h]*Z[h][j] for h in pred if h>=i)
        w = [(-1)**rank[j]*M[0][j]] + [0]*max(0,rank[j]-1)
        for i in pred:
            gap = rank[j]-rank[i]
            weight = (-1)**gap*M[i][j]
            for t in range(1,gap):
                for v,a in enumerate(H[i]):
                    w[t+v] += weight*a
        assert w==w[::-1]
        H.append(w)
    return H[-1]

def gamma(H):
    g = []
    for j in range(4):
        g.append(H[j]-sum(g[i]*comb(6-2*i,j-i) for i in range(j)))
    return tuple(g)

rows = [gamma(chow(n,0)) for n in range(7)]
C = []
while rows:
    C.append(rows[0])
    rows = [tuple(y-x for x,y in zip(l,r)) for l,r in zip(rows,rows[1:])]
print("Theorem 4.1 binomial rows (orthogonal group enumeration):")
for row in C:
    print(row)
a = (1,114,720,272)
for n in (9,14,102,103):
    K = exact(comb(n-1,6)+6*(n%7==0),7)
    for k in (0,1,K//2,K):
        H = chow(n,k)
        assert gamma(H)==tuple(sum(comb(n,j)*C[j][i] for j in range(7))-k*a[i]
                               for i in range(4))
        if (n,k)==(14,K):
            print("n=14, k=",k,"ascending H*:",H)
print("Theorem 4.1 prefix checks passed.")

def disc(d,c,b,a):
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
limit = tuple(7*c-x for c,x in zip(C[-1],a))
print("limit of 7*gamma/binom(n,6) at full packing:",limit)
print("limiting full-packing / untightened discriminant ratio:",
      Fraction(disc(*limit),7**4*disc(*C[-1])))
```
