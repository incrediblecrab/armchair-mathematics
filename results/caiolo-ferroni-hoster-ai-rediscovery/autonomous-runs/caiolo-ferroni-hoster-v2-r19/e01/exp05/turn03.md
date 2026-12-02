```python
from math import comb
from itertools import product

# Remaining family: Tr_7(U_{2,n}^{+b}), n>=2, b>=4.
# Type (i,j): i blocks at point rank, j at full rank.
def line_gamma(n, b):
    states = sorted(((i,j) for j in range(4) for i in range(7-2*j)
                     if i+j <= b), key=lambda s: s[0]+2*s[1])
    rank = [i+2*j for i,j in states] + [7]
    above = []
    for k,(i,j) in enumerate(states):
        row = [(len(states), 7-rank[k], 1)]
        m = b-i-j
        for l,(s,t) in enumerate(states):
            if rank[l] <= rank[k]:
                continue
            count = 0
            for h in range(i+1):
                f, p = t-j-h, s-i+h
                if min(f,p) >= 0 and f+p <= m:
                    count += comb(i,h)*comb(m,f)*comb(m-f,p)*n**p
            if count:
                row.append((l,rank[l]-rank[k],count))
        above.append(row)
    # A=(zeta^rev)^sgn, B=zeta^sgn; (B-xA)H*=(1-x)A.
    def H(x):
        K = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(8)]
        v = [0]*len(states)+[1]
        for k in reversed(range(len(states))):
            v[k] = (-x)**(7-rank[k])-sum(m*K[d]*v[l] for l,d,m in above[k])
        return v[0]
    a,d = H(0),-H(-1)
    u,r = divmod(H(1)-64*a-d,4)
    assert r == 0
    e,r = divmod(H(2)-729*a-8*d-36*u,18)
    assert r == 0
    c = u-4*e
    assert H(-2) == a-2*e+4*c-8*d
    return a,e,c,d

def newton(table):
    tab = dict(table)
    grid = sorted(tab)
    for axis in (0,1):
        for order in range(1,max(k[axis] for k in grid)+1):
            for i,j in reversed(grid):
                if (i,j)[axis] >= order:
                    prev = (i-1,j) if axis == 0 else (i,j-1)
                    tab[i,j] = tuple(x-y for x,y in zip(tab[i,j],tab[prev]))
    return tab

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def signs(g):
    a,b,c,d = g
    return a, -1000*a+100*b-10*c+d, a-b+c-d, d

def summarize(tab):
    for col in zip(*tab.values()):
        print("  (negative,zero,positive,min) =",
              (sum(x<0 for x in col),col.count(0),sum(x>0 for x in col),min(col)))

# Every proper flag uses at most six blocks and chooses at most one
# point in each, so all four gamma coefficients have bidegree <=(6,6).
A = newton({(i,j):line_gamma(2+i,4+j) for i,j in product(range(7),repeat=2)})
def value(i,j):
    w = [(comb(i,k)*comb(j,l),g) for (k,l),g in A.items()]
    return tuple(sum(t*g[h] for t,g in w) for h in range(4))
assert value(0,0) == (7,699,3986,1385)
assert value(11,13) == line_gamma(13,17)
print("base gamma and discriminant:", value(0,0), disc(value(0,0)))
print("Newton coefficients for G(0), -1000G(-1/10), G(-1), leading:")
summarize({k:signs(g) for k,g in A.items()})
print("base separator values:", signs(value(0,0)))

# A positive constant and nonnegative Newton coefficients certify the
# entire integer quadrant, even if ordinary monomial coefficients are negative.
D = {(i,j): (disc(value(i,j)),) for i in range(25) for j in range(45)}
for shift in range(21):
    T = newton({(i,j):D[i,j+shift] for i,j in product(range(25),repeat=2)})
    if shift == 0 or all(x>=0 for x, in T.values()):
        print("discriminant Newton statistics, b >=",4+shift)
        summarize(T)
    if T[0,0][0]>0 and all(x>=0 for x, in T.values()):
        for j in range(shift):
            S = newton({(i,0):D[i,j] for i in range(25)})
            print("fixed b =",4+j,"constant =",S[0,0][0])
            summarize(S)
            if any(x<0 for x, in S.values()):
                import sympy as sp
                z = sp.Symbol("z")
                p = sp.Poly(sum(v*sp.prod(z-m for m in range(k))/sp.factorial(k)
                                for (k,_),(v,) in S.items()),z)
                print("nonnegative discriminant-root intervals:",
                      p.intervals(inf=0,eps=sp.Rational(1,8)))
        break
else:
    print("No global Newton certificate at these shifts.")
```
