```python
from itertools import accumulate
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic
import sympy as sp

def cofactors(r, t):
    x = [t+2*r-2-2*i for i in range(r)]
    z = [v*v for v in x]
    f = prod(x)*prod(z[i]-z[j] for j in range(r) for i in range(j))
    h = [x[i]*prod(abs(z[i]-z[j]) for j in range(r) if i != j) for i in range(r)]
    return [[0 if i == j else (1 if i > j else -1)*(-1)**((i+j-1)%2)*
             (f*abs(z[i]-z[j])//(h[i]*h[j])) for j in range(r)] for i in range(r)]

def weights(r, t, norm):
    c = cofactors(r,t)
    s = 2*r-3
    b = [comb(k+s-1,s-1) for k in range(t+1)]
    w, prev = [0]*(t+1), []
    for u in range(1,t+1):
        row = [sum(b[u-i]*c[i][j] for i in range(min(r,u+1)))
               for j in range(min(r,u))]
        row += [0]*(u-len(row))
        for _ in range(s):
            row = list(accumulate(row))
        for q in range(1,u):
            row[q] += prev[q-1]
        prev = row
        for q,m in enumerate(row):
            assert m >= 0
            w[t] += (u-q)*m
            w[u-1] -= (t-q+1)*m
            if q:
                w[q-1] += (t-u+1)*m
    assert w[t]*prod(i+j-1 for j in range(1,r+1) for i in range(1,j+1)) == \
        norm*prod(t+i+j-2 for j in range(1,r+1) for i in range(1,j+1))
    return w

def scaled_power(values, start):
    # Return d! times the power coefficients, from nodes start,...,start+d.
    d = len(values)-1
    diff = []
    while values:
        diff.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    p, scale = [diff[-1]], 1
    for k in range(d-1,-1,-1):
        scale *= k+1
        e = start+k
        p = [scale*diff[k]-e*p[0], *(a-e*b for a,b in zip(p,p[1:])), p[-1]]
    return p

def times_linear(row, j):
    return [j*row[0], *(a+j*b for a,b in zip(row,row[1:])), row[-1]]

def evaluate(p, x):
    s = 0
    for c in reversed(p):
        s = s*x+c
    return s

def scan(r):
    # Q(t,a) = (a+1)...(a+d) Omega(t,a)/H_a(t), d=r(r+1)/2.
    # The a-cell chain and order-polynomial reciprocity give divisibility by
    # H_a(t), hence deg_t Q <= d. At t=1,...,d+1 the boundary sum is a
    # linear combination of binom(a+s-1,s-1), 1<=s<=t. Clearing H_a(t)
    # thus gives deg_a Q <= d at each node, hence identically.
    d = r*(r+1)//2
    norm = cofactors(r,1)[1][0]
    W = [weights(r,t,norm) for t in range(1,d+3)]
    fd = factorial(d)
    grid = []
    for a in range(3,d+5):
        h = [0]+[comb(a+s-1,s-1) for s in range(1,d+3)]
        vals = []
        D = prod(range(a+1,a+d+1))
        for t,w in enumerate(W,1):
            count, rem = divmod(sum(u*v for u,v in zip(w,h)),norm)
            assert rem == 0
            q, rem = divmod(D*count,h[t])
            assert rem == 0
            vals.append(q)
            if (r,a)==(3,3) and t <= 8:
                assert count == [1,22,205,1200,5208,18312,55044,146520][t-1]
        coeff = scaled_power(vals[:-1],1)
        assert evaluate(coeff,d+2) == fd*vals[-1]
        grid.append(coeff)

    if r <= 8:
        x = sp.Symbol("a")
        p = scaled_power([row[0] for row in grid[:-1]],3)
        num = sp.Poly.from_list(p[::-1],x).as_expr()
        den = fd**2 * prod(x+j for j in range(d+1))
        print("r",r,"linear coefficient for every a>=3:",sp.factor(sp.cancel(num/den)),flush=True)

    # Matrix entry (k,i) is d! [t^i] Delta_a^k Q(t,3).
    rows = []
    while len(grid)>1:
        rows.append(grid[0])
        grid = [[v-u for u,v in zip(a,b)] for a,b in zip(grid,grid[1:])]
    assert not any(grid[0])  # independent node in the a direction
    if all(min(p)>=0 for p in rows):
        print("r",r,"ALL a>=3 certified: Q nonnegative in t, binom(a-3,k);",
              "positive matrix entries",sum(v>0 for p in rows for v in p),
              "of",(d+1)**2,flush=True)
        return True

    # If division by all of H_a(t) was too strong, retain some chain factors.
    rows = [times_linear(times_linear(p,1),2) for p in rows]
    for A in range(3,65):
        if min(rows[0]) < 0:
            i = next(i for i,v in enumerate(rows[0]) if v<0)
            den = fd*factorial(A)*prod(range(A+1,A+d+1))
            print("COUNTEREXAMPLE r,a",r,A,"lambda",(r+A-1,*range(r,0,-1)),
                  "mu",(r-1,),"degree",i+1,"coefficient",Fraction(rows[0][i],den),flush=True)
            return False
        if all(min(p)>=0 for p in rows):
            print("r",r,"ALL a>=3 certified: finite prefix through",A-1,
                  "and nonnegative Newton matrix for a>=",A,flush=True)
            return True
        rows = [times_linear([u+v for u,v in zip(p,q)],A)
                for p,q in zip(rows,rows[1:])] + [times_linear(rows[-1],A)]
    print("r",r,"finite prefix positive; infinite-a certificate inconclusive",flush=True)
    return True

start = monotonic()
for r in range(3,20):
    before = monotonic()
    if not scan(r):
        break
    if monotonic()-start + 2*(monotonic()-before) > 250:
        break
```
