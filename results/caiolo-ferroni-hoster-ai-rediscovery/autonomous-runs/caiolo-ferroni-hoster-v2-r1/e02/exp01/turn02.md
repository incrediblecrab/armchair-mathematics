```python
from functools import cache
from itertools import product
from math import comb, factorial
from time import monotonic
import sympy as sp

# Strengthen the quartic test: compute the entire discriminant in
# Q=q-2, S=s-2, m. Nonnegative monomial coefficients would exclude
# collisions for all field sizes simultaneously, not just the initial grid.
start = monotonic()
t = sp.symbols("t")

@cache
def gb(n,k,q):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1,k-1,q) + q**k*gb(n-1,k,q)

@cache
def inter(n,f,i,q):
    c = tuple(gb(f,u,q)*gb(n-f,i-u,q)*q**((f-u)*(i-u))
              for u in range(min(f,i)+1))
    assert sum(c) == gb(n,i,q)
    return c

@cache
def weights(d,aug):
    h = d-1+aug
    return tuple((-1)**(d+1+j)*comb(h-j,j) for j in range(h//2+1))

def aggregate(L,n,aug):
    out = [0]*((n-1+aug)//2+1)
    for e in range(n):
        for j,w in enumerate(weights(n-e,aug)):
            for i,v in enumerate(L[e]):
                out[i+j] += w*v
    return tuple(out)

def layers(n):
    return [[0]*(e//2+1) for e in range(n)]

def add(L,e,p,c):
    for j,w in enumerate(p):
        L[e][j] += c*w

def geometry(q,s):
    @cache
    def ordinary(a,b,k):
        n = a+b+k
        if not n:
            return (1,)
        L = layers(n)
        for i,j,u in product(range(a+1),range(b+1),range(k+1)):
            e = i+j+u
            if e < n:
                add(L,e,ordinary(i,j,u),gb(a,i,q)*gb(b,j,s)*comb(k,u))
        return aggregate(L,n,1)

    @cache
    def decorated_layers(a,b,m):
        n = a+b
        L = layers(n)
        for i,j in product(range(a+1),range(b+1)):
            if i+j == n:
                continue
            c = [0]*4
            for u,nu in enumerate(inter(a,2,i,q)):
                for v,nv in enumerate(inter(b,1,j,s)):
                    c[u+v] += nu*nv
            if c[3]:
                add(L,i+j,decorated(i,j,m),c[3])
            for k in range(min(2,m)+1):
                N = comb(m,k)*sum(c[:3-k])
                if N:
                    add(L,i+j+k,ordinary(i,j,k),N)
        return L

    @cache
    def decorated(a,b,m):
        return aggregate(decorated_layers(a,b,m),a+b,1)

    def coefficients(a,b,r):
        A,B,C = (aggregate(decorated_layers(a,b,m),r,0) for m in (0,1,2))
        # Coefficients of 2G in (1,m,m^2), grouped by ascending t degree.
        return tuple(v for x,y,z in zip(A,B,C)
                     for v in (2*x,4*y-3*x-z,z-2*y+x))
    return coefficients

def extend(vals,n):
    v = list(vals)
    out = v[:]
    tails = []
    while v:
        tails.append(v[-1])
        v = [y-x for x,y in zip(v,v[1:])]
    for _ in range(len(out),n):
        for j in range(len(tails)-2,-1,-1):
            tails[j] += tails[j+1]
        out.append(tails[0])
    return out

def powers(vals):
    # Given P(0),...,P(d), recover integer monomial coefficients.
    v = list(vals)
    newton = []
    while v:
        c,rem = divmod(v[0],factorial(len(newton)))
        assert rem == 0
        newton.append(c)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [newton[-1]]
    for j in range(len(newton)-2,-1,-1):
        p = ([newton[j]-j*p[0]] +
             [p[i-1]-j*p[i] for i in range(1,len(p))] + [p[-1]])
    return p

def axis(line,fn):
    return list(zip(*(fn(col) for col in zip(*line))))

def grid_map(g,fx,fy):
    g = [axis(row,fy) for row in g]
    return list(zip(*(axis(col,fx) for col in zip(*g))))

def quartic(c):
    e,d,v,b,a = c
    I = 12*a*e-3*b*d+v*v
    J = 72*a*v*e+9*b*v*d-27*a*d*d-27*b*b*e-2*v**3
    D,rem = divmod(4*I**3-J**2,27)
    assert rem == 0
    return D

def at_m(row,m):
    return tuple(row[k]+m*(row[k+1]+m*row[k+2]) for k in range(0,15,3))

def horner(p,x):
    v = 0
    for c in reversed(p):
        v = v*x+c
    return v

def specialize(grid,Q,S,m):
    return horner([horner([horner(v,m) for v in row],S) for row in grid],Q)

def neg_count(c):
    p = sp.Poly.from_list(c[::-1],t,domain=sp.QQ)
    seq = p.sturm()
    def V(values):
        signs = [1 if v>0 else -1 for v in values if v]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return V(p.LC()*(-1)**p.degree() for p in seq)-V(p.eval(0) for p in seq)

targets = [(a,b,r) for a,b in product((4,5,6),repeat=2)
           for r in (9,10) if r <= a+b]
small = {key:[] for key in targets}

# Degree bound: projecting a chain onto a summand of dimension a gives
# a partial flag. Counts for prescribed intersection dimensions have
# nonnegative coefficients and sum to an ordinary Gaussian flag count.
# Thus deg_q <= binom(a,2), and independently deg_s <= binom(b,2).
for Q in range(16):
    rows = {key:[] for key in targets if Q <= comb(key[0],2)}
    for S in range(16):
        get = geometry(Q+2,S+2)
        for key,row in rows.items():
            if S <= comb(key[1],2):
                row.append(get(*key))
    for key,row in rows.items():
        small[key].append(row)

print("Exact gamma interpolation tables ready",round(monotonic()-start,1),flush=True)
for key in targets:
    a,b,r = key
    g = small[key]
    qa,sb = comb(a,2),comb(b,2)
    gp = grid_map(g,powers,powers)
    lc = [v for row in gp for cell in row for v in cell[-3:]]
    ct = [v for row in gp for cell in row for v in cell[:3]]
    # The quartic discriminant has total degree 6 in the five t-coefficients.
    wide = grid_map(g,lambda col:extend(col,6*qa+1),lambda col:extend(col,6*sb+1))
    for i,row in enumerate(wide):
        wide[i] = [powers([quartic(at_m(cell,m)) for m in range(13)]) for cell in row]
    dp = grid_map(wide,powers,powers)
    dc = [v for row in dp for cell in row for v in cell]
    # Check all three extrapolations together, using a fresh geometry and an
    # m outside the interpolation range. These q,s need not be field sizes:
    # Gaussian recurrences are polynomial identities at integer arguments.
    Q,S,m = 6*qa+2,6*sb+3,17
    fresh = geometry(Q+2,S+2)(*key)
    assert specialize(dp,Q,S,m) == quartic(at_m(fresh,m))
    n = neg_count(at_m(g[0][0],0))
    print("base",key,"Sturm at origin",n,
          "negative coefficients (disc,LC,constant)",
          (sum(v<0 for v in dc),sum(v<0 for v in lc),sum(v<0 for v in ct)),
          "disc positive/zero",sum(v>0 for v in dc),dc.count(0),
          "disc minimum positive",min(v for v in dc if v>0),
          "origin disc,LC,constant",(dc[0],lc[0],ct[0]),
          "seconds",round(monotonic()-start,1),flush=True)
```
