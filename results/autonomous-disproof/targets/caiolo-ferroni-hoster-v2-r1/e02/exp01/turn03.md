```python
from functools import cache
from itertools import product
from math import comb, factorial
from decimal import Decimal, localcontext, Inexact, Rounded
from time import monotonic
import sympy as sp

start = monotonic()

@cache
def gb(n,k,q):
    if not 0 <= k <= n:
        return 0
    if k in (0,n):
        return 1
    return gb(n-1,k-1,q) + q**k*gb(n-1,k,q)

@cache
def sub(n,f,i,q):
    v = tuple(gb(f,u,q)*gb(n-f,i-u,q)*q**((f-u)*(i-u))
              for u in range(min(f,i)+1))
    assert sum(v) == gb(n,i,q)
    return v

@cache
def wt(d,aug):
    h = d-1+aug
    return tuple((-1)**(d+1+j)*comb(h-j,j) for j in range(h//2+1))

def finish(L,n,aug):
    out = [0]*((n-1+aug)//2+1)
    for e in range(n):
        for j,c in enumerate(wt(n-e,aug)):
            for k,v in enumerate(L[e]):
                out[j+k] += c*v
    return tuple(out)

def layers(n):
    return [[0]*(e//2+1) for e in range(n)]

def add(L,e,p,c):
    for k,v in enumerate(p):
        L[e][k] += c*v

def geometry(q,s):
    @cache
    def ordinary(a,b,k):
        n = a+b+k
        if n == 0:
            return (1,)
        L = layers(n)
        for i,j,u in product(range(a+1),range(b+1),range(k+1)):
            if i+j+u < n:
                add(L,i+j+u,ordinary(i,j,u),gb(a,i,q)*gb(b,j,s)*comb(k,u))
        return finish(L,n,1)

    @cache
    def dec_layers(a,b,m):
        n = a+b
        L = layers(n)
        for i,j in product(range(a+1),range(b+1)):
            if i+j == n:
                continue
            c = [0]*4
            for u,nu in enumerate(sub(a,2,i,q)):
                for v,nv in enumerate(sub(b,1,j,s)):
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
        return finish(dec_layers(a,b,m),a+b,1)

    def get(a,b,r):
        A,B,C = (finish(dec_layers(a,b,m),r,0) for m in (0,1,2))
        return tuple(v for x,y,z in zip(A,B,C)
                     for v in (2*x,4*y-3*x-z,z-2*y+x))
    return get

def powers(vals):
    v = list(vals)
    c = []
    while v:
        a,rem = divmod(v[0],factorial(len(c)))
        assert rem == 0
        c.append(a)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [c.pop()]
    while c:
        j = len(c)-1
        p = [c.pop()-j*p[0]]+[p[i-1]-j*p[i] for i in range(1,len(p))]+[p[-1]]
    return p

def axis(line):
    return list(zip(*(powers(v) for v in zip(*line))))

def interpolate(grid):
    return list(zip(*(axis(col) for col in zip(*(axis(row) for row in grid)))))

def IJ(e,d,c,b,a):
    return 12*a*e-3*b*d+c*c, 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3

def certificate(g):
    # Polynomial variables Q=q-2, S=s-2, m. Pack the five polynomials
    # into integers with enough space that all output coefficients are
    # recoverable, including negatives. Decimal supplies exact fast products.
    nx,ny = 6*(len(g)-1)+1,6*(len(g[0])-1)+1
    terms = [dict() for _ in range(5)]
    for i,row in enumerate(g):
        for j,cell in enumerate(row):
            for h,v in enumerate(cell):
                if v:
                    terms[h//3][i+nx*(j+ny*(h%3))] = v
    e,d,c,b,a = [sum(map(abs,P.values())) for P in terms]
    Imax = 12*a*e+3*b*d+c*c
    Jmax = 72*a*c*e+9*b*c*d+27*a*d*d+27*b*b*e+2*c**3
    bound = 4*Imax**3+Jmax**2
    width = len(str(2*bound+1))
    radix = 10**width
    N = nx*ny*13
    def pack(P,sign):
        top = max(P)
        chunks = ['0'*width]*(top+1)
        for k,v in P.items():
            if sign*v > 0:
                chunks[top-k] = str(sign*v).zfill(width)
        return Decimal(''.join(chunks))
    with localcontext() as ctx:
        ctx.prec = N*width+100
        ctx.Emax = ctx.prec+10
        ctx.traps[Inexact] = ctx.traps[Rounded] = True
        I,J = IJ(*(pack(P,1)-pack(P,-1) for P in terms))
        num = 4*I**3-J**2
        sign = -1 if num < 0 else 1
        raw = format(num.copy_abs(),'f').zfill(N*width)
    assert len(raw) == N*width
    carry = neg = pos = 0
    minimum = None
    for k in range(N):
        end = (N-k)*width
        v = int(raw[end-width:end])+carry
        carry = int(2*v > radix)
        v = sign*(v-carry*radix)
        assert abs(v) <= bound and v%27 == 0
        v //= 27
        if k == 0:
            origin = v
        neg += v < 0
        pos += v > 0
        if v > 0 and (minimum is None or v < minimum):
            minimum = v
    assert carry == 0
    I,J = IJ(*(P.get(0,0) for P in terms))
    assert 27*origin == 4*I**3-J**2
    lc,ct = terms[-1],terms[0]
    return (neg,pos,N-neg-pos,minimum,origin,
            sum(v<0 for v in lc.values()),sum(v<0 for v in ct.values()),
            lc.get(0,0),ct.get(0,0))

targets = sorted((a,b,r) for a,b in product((4,5,6),repeat=2)
                 for r in (9,10) if r <= a+b)
tables = {key:[] for key in targets}
# Each projected flag's q-degree is at most that of a complete flag,
# binom(a,2): intersection-refined flag counts have nonnegative
# coefficients and sum to the ordinary Gaussian flag count.
for Q in range(16):
    rows = {k:[] for k in targets if Q <= comb(k[0],2)}
    for S in range(16):
        get = geometry(Q+2,S+2)
        for key,row in rows.items():
            if S <= comb(key[1],2):
                row.append(get(*key))
    for key,row in rows.items():
        tables[key].append(row)
    if Q in (0,6,10,15):
        print("gamma tables through Q =",Q,"seconds",round(monotonic()-start,1),flush=True)

t = sp.symbols("t")
for key,table in tables.items():
    g = interpolate(table)
    fresh = geometry(21,23)(*key)
    assert fresh == tuple(sum(cell[k]*19**i*21**j for i,row in enumerate(g)
                              for j,cell in enumerate(row)) for k in range(15))
    p = sp.Poly.from_list(table[0][0][::3][::-1],t,domain=sp.QQ)
    seq = p.sturm()
    def V(xs):
        a = [v>0 for v in xs if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    roots = V(f.LC()*(-1)**f.degree() for f in seq)-V(f.eval(0) for f in seq)
    print(key,"origin negative roots",roots,
          "(negative,positive,zero disc coeffs; min positive; origin disc;"
          " #negative LC,constant coeffs; origin LC,constant)",
          certificate(g),"seconds",round(monotonic()-start,1),flush=True)
```
