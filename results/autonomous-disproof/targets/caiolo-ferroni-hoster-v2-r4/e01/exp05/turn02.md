```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction

@cache
def gaussian(n, q):
    rows = [[1]]
    for a in range(1, n+1):
        p = rows[-1]
        rows.append([1] + [p[i-1] + q**i*p[i] for i in range(1,a)] + [1])
    return rows

@cache
def geom(j):
    # Gamma vector of 1+x+...+x^j.
    return tuple((-1)**k*comb(j-k,k) for k in range(j//2+1))

@cache
def plan(n, r):
    c = 2*n-r
    out = []
    for a,b in product(range(n+1), repeat=2):
        d = a+b-c
        if d <= 0:
            continue
        jumps = [[] for _ in range(d)]
        for i in range(a+1):
            for j in range(b+1):
                if 0 < i+j < d:
                    jumps[i+j].append((i,j,(a-i)*(n+1)+b-j))
        out.append((a,b,d,jumps))
    return out

def gamma(n,r,q,s):
    # A=(F*)^{-1}, B=(zeta^rev)^sgn, so A H*=B by Props. 4.6-4.7.
    # The unique top contributes (-1)^(d+1) [d]_x after subtraction.
    G,J = gaussian(n,q),gaussian(n,s)
    H = [None]*(n+1)**2
    for a,b,d,jumps in plan(n,r):
        v = [(-1)**(d+1)*x for x in geom(d-1)]
        for l in range(1,d):
            tail = [0]*((d-l-1)//2+1)
            for i,j,idx in jumps[l]:
                w = G[a][i]*J[b][j]
                for k,x in enumerate(H[idx]):
                    tail[k] += w*x
            for k,x in enumerate(geom(l)):
                w = (-1)**(l+1)*x
                for m,y in enumerate(tail):
                    v[k+m] += w*y
        H[a*(n+1)+b] = v
    return H[-1]

def differences(row):
    # Coefficients in the basis binom(q-2,i), from values at q=2,3,...
    result = []
    while row:
        result.append(row[0])
        row = [[y-x for x,y in zip(u,v)] for u,v in zip(row,row[1:])]
    return result

def gamma_table(n,r):
    # Each flag count has degree <= binom(n,2) IN EACH field size:
    # Gaussian degrees sum to sum_{i<j} d_i*d_j for a composition of n.
    # Thm. 4.9 transfers this bound to every gamma coefficient.
    D = comb(n,2)
    values = {}
    for q in range(2,D+3):
        for s in range(q,D+3):
            values[q,s] = values[s,q] = gamma(n,r,q,s)
    cols = [differences([values[q,s] for q in range(2,D+3)]) for s in range(2,D+3)]
    rows = [differences([col[i] for col in cols]) for i in range(D+1)]
    # Check interpolation off-grid before using the sign certificate.
    q,s = D+4,2*D+7
    check = [0]*len(rows[0][0])
    for i,row in enumerate(rows):
        for j,g in enumerate(row):
            w = comb(q-2,i)*comb(s-2,j)
            for k,v in enumerate(g):
                check[k] += w*v
    assert check == gamma(n,r,q,s)
    assert all(rows[i][j] == rows[j][i] for i in range(D+1) for j in range(i))
    return [rows[0][0]] + [rows[i][j] for i in range(D+1) for j in range(i+1)
                            if (i or j) and any(rows[i][j])]

def ev(g,p,bp):
    # b^k times reversed gamma evaluated at -p/b.
    v = g[0]
    for i in range(1,len(g)):
        v = -p*v + bp[i]*g[i]
    return v

def separators(gs):
    k = len(gs[0])-1
    assert gs[0][0] > 0 and gs[0][-1] > 0
    assert all(g[0] >= 0 and g[-1] >= 0 for g in gs)
    mesh = sorted({Fraction(i,32)*Fraction(2)**e for e in range(-18,20)
                   for i in range(32,64)})
    good = []
    for u in mesh:
        p,b = u.as_integer_ratio()
        bp = [b**i for i in range(k+1)]
        v = ev(gs[0],p,bp)
        if not v:
            continue
        sig = 1 if v>0 else -1
        if all(sig*ev(g,p,bp) >= 0 for g in reversed(gs[1:])):
            good.append((u,sig))
    blocks = []
    for u,sig in good:
        if not blocks or sig != blocks[-1][0]:
            blocks.append((sig,[]))
        blocks[-1][1].append(u)
    simple = [(sign, str(min(us,key=lambda u:(u.denominator,u.numerator)))) for sign,us in blocks]
    path = [(1,'0')] + simple + [((-1)**k,'infinity')]
    changes = sum(a[0]!=b[0] for a,b in zip(path,path[1:]))
    return k,changes,simple

assert gamma(4,6,2,2) == [12096,188728,226169]
assert gamma(4,7,2,2) == [11264,325648,901448,181606]
assert gamma(5,8,2,2) == [3461120,141653008,647302572,384230273]
for n in range(6,11):
    r = 2*n-2
    gs = gamma_table(n,r)
    k,changes,cert = separators(gs)
    print("n,r", (n,r), "nonzero Newton coefficient vectors up to symmetry", len(gs),
          "gamma degree", k, "universally certified sign changes", changes,
          "signed probes in increasing order of -t", cert, flush=True)
```
