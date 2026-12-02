```python
from math import comb
from fractions import Fraction

def rk(F):
    d,a,b = F
    return d+a+2*b

O = (0,0,0)
types = sorted([(d,a,b) for d in range(3) for a in range(7) for b in range(4)
                if a+b and d+a+2*b <= 6], key=rk)

def count(q,F,G):
    d,a,b = F
    e,c,h = G
    if e>d or h>b or c+h>a+b:
        return 0
    p = sum(comb(a,j)*comb(b-h,c-j)*(q+1)**(c-j)
            for j in range(max(0,c-b+h),min(a,c)+1))
    return (q+1 if (d,e)==(2,1) else 1)*q**((d-e)*(c+2*h))*comb(b,h)*p

# Directly from the incidence definitions: A=(zeta^rev)^sgn,
# K=A^(-1) zeta^sgn, C=(x*A-zeta^sgn)/(x-1), H*=C^(-1) A.
# Store P[F]=(C^(-1))[0,F]. C[G,F]=(-1)^k(1+...+x^k).
def rec(q,F,r,P,want_H):
    out = [0]*(r+1)
    for G,v in P.items():
        k = r-rk(G)
        if k<=0:
            continue
        n = count(q,F,G)
        if not n:
            continue
        coeff = (-1)**(k+1)*n
        # For H*, the factor x^k from A cancels the last term.
        for j,u in enumerate(v):
            for i in range(k+1-want_H):
                out[i+j] += coeff*u
    return out

def make_row(q):
    P = {O:[1]}
    for F in types:
        P[F] = rec(q,F,rk(F),P,False)
    row = []
    for m in range(3,12):
        h = rec(q,(2,0,m),7,P,True)
        g = []
        for k in range(4):
            g.append(h[k]-sum(g[j]*comb(6-2*j,k-j) for j in range(k)))
        assert h[7]==0 and h[:7]==h[6::-1]
        assert all(h[k]==sum(g[j]*comb(6-2*j,k-j) for j in range(4)
                             if 0<=k-j<=6-2*j) for k in range(7))
        row.append(g)
    return row

def dif(v):
    v = list(v)
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

grid = [make_row(q) for q in range(2,25)]
assert grid[0][0] == [103068,3049581,8505372,1717866]
assert grid[1][0] == [33375888,797416718,1868066775,323422208]
# Coefficients of the entire cubic in the bivariate Newton basis.
B = {}
for k in range(4):
    rows = [list(dif(g[k] for g in row)) for row in grid]
    for j in range(len(rows[0])):
        for i,v in enumerate(dif(row[j] for row in rows)):
            if v:
                assert i<=19 and j<=6
                B.setdefault((i,j),[0]*4)[k] = v

def info(vals):
    return (vals[0],sum(v>0 for v in vals),sum(v<0 for v in vals),
            min((v for v in vals if v>0),default=None))

keys = sorted(B)
assert keys[0] == (0,0)
print("Direct incidence calculation: Newton coefficients (constant, #positive, #negative, smallest positive)")
for k in (0,3):
    print("gamma",k,info([B[key][k] for key in keys]))

# Seek fixed negative rational separators for all the cubics at once.
for s in map(Fraction,["-3","-2","-1","-1/2","-1/3","-1/4","-1/5","-1/6","-1/8","-1/10","-1/12"]):
    a,b = s.numerator,s.denominator
    vals = [sum(v*a**k*b**(3-k) for k,v in enumerate(B[key])) for key in keys]
    print(s,"b^3*Gamma(s): constant, positive, negative =",info(vals)[:3])
print("Newton support sizes by m-index:",
      [sum(j==t for i,j in keys) for t in range(7)])
```
