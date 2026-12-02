```python
from pathlib import Path
from functools import cache, reduce
from itertools import combinations
from math import comb, factorial, gcd
from time import monotonic
import decimal, gzip, json, sympy as sp

# A nonvanishing discriminant on the connected quadrant q,s >= 2,
# together with the Sturm count at (2,2), excludes a collision throughout.
path = Path("pg-freeproduct-c6no5b1g/coeffs.json.gz")
with gzip.open(path, "rt") as f:
    data = json.load(f)["polynomials"]

try:
    from gmpy2 import mpz as Big
    backend = "gmpy2"
except ImportError:
    try:
        from flint import fmpz as Big
        backend = "flint"
    except ImportError:
        Big = decimal.Decimal
        backend = "decimal"
binary = backend != "decimal"
print("exact packing backend", backend, flush=True)

@cache
def shift_row(n):
    return tuple(comb(n,k) << (n-k) for k in range(n+1))

def shift2(p):
    z, out = {}, {}
    for m,n,c in p:
        for i,v in enumerate(shift_row(m)):
            z[i,n] = z.get((i,n),0) + c*v
    for (i,n),c in z.items():
        for j,v in enumerate(shift_row(n)):
            out[i,j] = out.get((i,j),0) + c*v
    return {ij:c for ij,c in out.items() if c}

def pack(p, stride, width, base):
    top = max(i+stride*j for i,j in p)
    arr = [0]*(top+1)
    for (i,j),c in p.items():
        arr[i+stride*j] = c
    sign = 1 if arr[-1] > 0 else -1
    blocks, carry = [], 0
    for c in arr:
        carry, digit = divmod(sign*c+carry,base)
        blocks.append(digit.to_bytes(width,"little") if binary
                      else str(digit).zfill(width))
    assert carry == 0
    if binary:
        return sign*Big(int.from_bytes(b"".join(blocks),"little"))
    ans = Big("".join(reversed(blocks)))
    return ans if sign > 0 else ans.copy_negate()

def unpack(z, width, base):
    sign = 1 if z >= 0 else -1
    if binary:
        a = abs(int(z))
        buf = a.to_bytes((a.bit_length()+7)//8,"little")
        digits = (int.from_bytes(buf[i:i+width],"little")
                  for i in range(0,len(buf),width))
    else:
        buf = format(z.copy_abs(),"f")
        digits = (int(buf[max(0,i-width):i]) for i in range(len(buf),0,-width))
    carry = 0
    for v in digits:
        v += carry
        carry = int(2*v >= base)
        yield sign*(v-carry*base)
    if carry:
        yield sign

def polar_det(g):
    # For p=f', h=d*f-t*f', use the coefficients of
    # (p(X)h(Y)-h(X)p(Y))/(X-Y). Its signed determinant is d^(d-2)*disc(f).
    d = len(g)-1
    N = d-1
    p = [(i+1)*g[i+1] for i in range(d)]
    h = [(d-i)*g[i] for i in range(d)]
    M = [[0]*N for _ in range(N)]
    for i in range(1,d):
        for j in range(i):
            v = p[i]*h[j] - h[i]*p[j]
            for k in range(i-j):
                M[i-1-k][j+k] += v
    minors = {0:1}
    for size in range(1,N+1):
        nxt = {}
        for cols in combinations(range(N),size):
            mask = sum(1<<j for j in cols)
            nxt[mask] = sum((-1)**(size-1+k)*M[size-1][j]*minors[mask^(1<<j)]
                            for k,j in enumerate(cols))
        minors = nxt
    return (-1)**N * minors[(1<<N)-1]

t = sp.Symbol("t")
def verify(a,b):
    P = data[f"{a},{b}"]
    content = reduce(gcd,(c for p in P for m,n,c in p))
    qm = min(m for p in P for m,n,c in p)
    sm = min(n for p in P for m,n,c in p)
    polys = [shift2([(m-qm,n-sm,c//content) for m,n,c in p]) for p in P]
    d = len(polys)-1
    N = d-1
    dq = 2*N*max(i for p in polys for i,j in p)
    ds = 2*N*max(j for p in polys for i,j in p)
    stride = dq+1
    norm = max(sum(map(abs,p.values())) for p in polys)
    # Triangle bound for each Bezout entry, followed by Leibniz.
    bound = factorial(N)*(2*d**4*norm**2)**N
    width = ((bound.bit_length()+9)//8 if binary else len(str(2*bound))+1)
    base = (1 << (8*width)) if binary else 10**width
    assert 2*bound < base
    with decimal.localcontext() as ctx:
        if not binary:
            ctx.prec = width*stride*(ds+2)+100
            ctx.Emax, ctx.Emin = decimal.MAX_EMAX, decimal.MIN_EMIN
            ctx.traps[decimal.Rounded] = ctx.traps[decimal.Inexact] = True
        val = polar_det([pack(p,stride,width,base) for p in polys])
        pos = neg = total = 0
        firstneg = None
        for e,c in enumerate(unpack(val,width,base)):
            assert e < stride*(ds+1) and abs(c) <= bound
            if e == 0:
                corner = c
            total += c
            pos += c > 0
            neg += c < 0
            if c < 0 and firstneg is None:
                firstneg = (e%stride,e//stride)
    def f_at(off):
        co = [p.get((0,0),0) if off == 0 else sum(p.values()) for p in polys]
        return sp.Poly.from_list(co[::-1],t,domain=sp.ZZ)
    f = f_at(0)
    assert corner == d**(d-2)*f.discriminant() > 0
    assert total == d**(d-2)*f_at(1).discriminant()
    assert f.sqf_part().degree() == d and f.count_roots(-sp.oo,0) == d
    assert polys[-1].get((0,0),0) > 0
    # A nonzero binary-form discriminant can coexist with a simple root at
    # infinity. Separately certify fixed degree and absence of a zero root.
    endpoint_mins = tuple(min(p.values()) for p in (polys[0],polys[-1]))
    return pos,neg,firstneg,endpoint_mins

start = monotonic()
for r in (9,10,11):
    for a in range(3,r-2):
        if monotonic()-start > 185:
            print("stopping between splits at",r,a,flush=True)
            raise SystemExit
        before = monotonic()
        result = verify(a,r-a)
        print("(a,b)",(a,r-a),"positive/negative discriminant coefficients,",
              "first negative exponent, shifted endpoint minima:",result,
              "seconds",round(monotonic()-before,2),flush=True)
```
