```python
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
R = 16
q = sp.symbols("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one = Q**0
zero = one-one
C = [[one]]
for n in range(1, R+1):
    C.append([one]+[C[n-1][j-1]+Q**j*C[n-1][j] for j in range(1,n)]+[one])
U = [[(-1)**i*comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]

def geom(r,k,full):
    g = [one*((-1)**(r+1)*v) for v in U[r-1]]
    for j in range(1,r):
        f = (-1)**(j+1)*(C[r][j]-(C[k][j] if j<=k else zero))
        for i,a in enumerate(full[r-j]):
            w = f*a
            for h,b in enumerate(U[j]):
                g[i+h] += b*w
    return g

def horner(desc, x):
    y = 0
    for a in desc:
        y = y*x+a
    return y

def disc(g):
    m = len(g)-1
    der = [(j+1)*g[j+1] for j in range(m)] + [0]
    B = [[0]*m for _ in range(m)]
    for i in range(1,m+1):
        for j in range(i):
            c = g[i]*der[j]-g[j]*der[i]
            for h in range(i-j):
                B[i-1-h][j+h] += c
    prev, sign = 1, 1
    for j in range(m-1):
        if B[j][j] == 0:
            s = next((i for i in range(j+1,m) if B[i][j]),None)
            if s is None:
                return 0
            B[s],B[j] = B[j],B[s]
            sign = -sign
        a = B[j][j]
        for i in range(j+1,m):
            b = B[i][j]
            for h in range(j+1,m):
                B[i][h] = (a*B[i][h]-b*B[j][h])//prev
        prev = a
    value, rem = divmod(sign*B[-1][-1],g[-1]**2)
    assert rem == 0
    return value

def coefficients_at_two(g,D):
    # Recover Delta(2+y) over Z by forward differences, then change
    # from falling factorials to powers of y. No approximate arithmetic.
    cols = [[int(a) for a in p.all_coeffs()] for p in g]
    def at(q0):
        return disc([horner(c,q0) for c in cols])
    row = [at(2+y) for y in range(D+1)]
    newton = []
    fac = 1
    for j in range(D+1):
        a,b = divmod(row[0],fac)
        assert b == 0
        newton.append(a)
        row = [row[i+1]-row[i] for i in range(len(row)-1)]
        fac *= j+1
    p = [newton[-1]]
    for j in range(D-1,-1,-1):
        p = ([newton[j]-j*p[0]] +
             [p[i-1]-j*p[i] for i in range(1,len(p))] + [p[-1]])
    assert horner(reversed(p), D+1) == at(D+3)
    return p

full = {}
for r in range(1,R+1):
    full[r] = geom(r,0,full)
    if r < 5:
        continue
    m, N = (r-1)//2, comb(r,2)
    # Discriminant monomials have total degree 2m-2 and index
    # weight m(m-1), while deg_q(g_i) <= N-i.
    D = (2*m-2)*N-m*(m-1)
    lead = disc([comb(r-1-i,i) for i in range(m+1)])
    mins, bad = [], []
    for k in range(1,r):
        if monotonic()-start > 266:
            print("Time cutoff; rank",r,"completed k=1..",k-1,
                  "nonpositive shifted coefficients in cases",bad,flush=True)
            raise SystemExit
        g = geom(r,k,full)
        assert all(p.degree()==N-i and p.LC()==comb(r-1-i,i)
                   for i,p in enumerate(g))
        assert min(min(p.shift(2).all_coeffs()) for p in (g[0],g[-1])) > 0
        p = coefficients_at_two(g,D)
        assert p[-1] == lead and lead > 0
        mins.append(min(p))
        if min(p)<=0:
            bad.append(k)
    print("r",r,"k=1..",r-1,"deg Delta",D,"leading coeff",lead,
          "minimum over all k and all coefficients of Delta(2+y)",min(mins),
          "cases without strict coefficient certificate",bad,flush=True)
```
