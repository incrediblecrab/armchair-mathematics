```python
from functools import cache
from math import comb, factorial, gcd, lcm, prod
from decimal import Decimal, localcontext, Inexact
from time import monotonic
import sympy as sp
from sympy import QQ
from sympy.polys.rings import ring

# All-parameter rank 9. A positive quartic discriminant alone does NOT
# imply four real roots: certify four negative roots at the origin, too.
R,Q,S,Y,N = ring("Q,S,Y,N", QQ)
one,zero = R.one,R.zero
q,s = Q+2,S+2

@cache
def pts(f,side):
    return sum(((q,s)[side]**j for j in range(f)),zero)

@cache
def ga(n,k,side):
    if not 0 <= k <= n:
        return zero
    if k==0 or k==n:
        return one
    return ga(n-1,k-1,side)+(q,s)[side]**k*ga(n-1,k,side)

def choose(p,k):
    return prod((p-j for j in range(k)),start=one)*QQ(1,factorial(k))

@cache
def span(h,k):
    if k<h:
        return zero
    return choose(pts(h,1),k)-sum((ga(h,j,1)*span(j,k) for j in range(h)),zero)

def scaled(m,d,side,U):
    # Ambient point count p=[m]_v+v^(m-1)*U, m>=d.  Divide the factor
    # p-[j]_v by v^j *before* expansion, to keep degrees smaller.
    v = (q,s)[side]
    return [prod((pts(m-j,side)+v**(m-1-j)*U for j in range(i)),start=one)
            *prod((pts(j,side) for j in range(i+1,d+1)),start=one)
            for i in range(d+1)]

def rows(r):
    return [[zero]*(l//2+1) for l in range(r)]

def add(row,p,c):
    if c:
        for i,v in enumerate(p):
            row[i] += c*v

def solve(sr,inv=False):
    prev,cur = (),()
    for row in sr:
        p = row.copy()
        for j,c in enumerate(cur):
            p[j] -= c
        for j,c in enumerate(prev):
            p[j+1] -= c
        prev,cur = cur,p
    if inv:
        cur += [zero]*(len(sr)//2+1-len(cur))
        for j,c in enumerate(prev):
            cur[j+1] += c
    return tuple(cur)

@cache
def mixed(i,k):
    if i+k==0:
        return (one,)
    sr = rows(i+k)
    for u in range(i+1):
        for v in range(k+1):
            if (u,v)!=(i,k):
                add(sr[u+v],mixed(u,v),ga(i,u,0)*comb(k,v))
    return solve(sr,True)

def direct(r,ax,n):
    sr = rows(r)
    bk = [choose(n,k) for k in range(r)]
    for i,c in enumerate(ax):
        for k in range(r-i):
            add(sr[i+k],mixed(i,k),c*bk[k])
    return solve(sr)

def free_rows(r,a,n,bx,up):
    sr = rows(r)
    bk = [bx[0]*choose(n,k) for k in range(r)]
    for h,p in enumerate(up):
        if a+h<r:
            add(sr[a+h],p,bx[h])
    for i in range(a):
        for k in range(r-i):
            c = bk[k]-sum((bx[h]*span(h,k)
                           for h in range(min(i+k-a,len(bx)-1)+1)),zero)
            add(sr[i+k],mixed(i,k),ga(a,i,0)*c)
    return sr

@cache
def upper(a,f):
    return solve(free_rows(a+f,a,pts(f,1),[ga(f,h,1) for h in range(f+1)],
                           [upper(a,h) for h in range(f)]),True)

def disc27(a,b,c,d,e):
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c*c*c
    return 4*I**3-J**2

T = sp.Symbol("t")
assert disc27(24,50,35,10,1) == 27*144
def certify(label,g):
    den = lcm(*(int(c.denominator) for p in g for c in p.values()))
    ps = [{m:int(c*den) for m,c in p.items()} for p in g]
    cont = gcd(*(c for p in ps for c in p.values()))
    ps = [{m:c//cont for m,c in p.items()} for p in ps]
    orig = (0,0,0,0)
    anchor = [p.get(orig,0) for p in ps]
    P = sp.Poly.from_list(anchor[::-1],T,domain=QQ)
    anchor_ok = P.sqf_part().degree()==4 and P.count_roots(-sp.oo,0)==4
    positive = all(min(p.values())>=0 and p.get(orig,0)>0 for p in ps)
    assert anchor_ok and positive
    # The discriminant has degree 6 in the input coefficients. L bounds
    # each input's l1 norm; 40000*L^6 bounds the l1 norm of 27*disc.
    L = max(sum(map(abs,p.values())) for p in ps)
    rad = [1+6*max(m[j] for p in ps for m in p) for j in range(4)]
    bound = 40000*L**6
    # Interpolate one coordinate, packing the others. This avoids
    # constructing a single several-hundred-million-digit product.
    if prod(rad)*len(str(bound)) <= 4000000:
        axis = None
    else:
        active = [j for j in range(4) if rad[j]>1]
        options = [j for j in active if prod(rad)//rad[j]<=20000]
        axis = min(options,key=lambda j: rad[j]) if options else max(active,key=lambda j:rad[j])
    inner = [j for j in range(4) if j!=axis]
    stride = {j:prod(rad[k] for k in inner if k<j) for j in inner}
    size = prod(rad[j] for j in inner)
    D = 0 if axis is None else rad[axis]-1
    terms = [[(sum(m[j]*stride[j] for j in inner),
               0 if axis is None else m[axis],v) for m,v in p.items()] for p in ps]
    # The reconstructed outer polynomial is packed at an integer B.
    # Integrality of monomial interpolation is checked before decoding.
    w = (bound.bit_length()+8)//8
    B = 1<<(8*w)
    geom = (B**(D+1)-1)//(B-1)
    numer = prod(B-j for j in range(D+1))
    acc = [0]*size
    start = monotonic()
    for j in range(D+1):
        powj = [j**h for h in range(D//6+1)]
        vals = []
        for strip in terms:
            p = {}
            for u,h,c in strip:
                p[u] = p.get(u,0)+c*powj[h]
            vals.append(p)
        Lj = max(sum(p.values()) for p in vals)
        width = len(str(40000*Lj**6))+1
        blank,offset = "0"*width,"5"+"0"*(width-1)
        mid = int(offset)
        inputs = []
        for p in vals:
            end = max(p)
            chunks = [blank]*(end+1)
            for u,c in p.items():
                chunks[end-u] = str(c).zfill(width)
            inputs.append(Decimal("".join(chunks)))
        with localcontext() as ctx:
            ctx.prec = size*width+20
            ctx.Emax = max(ctx.Emax,ctx.prec+10)
            ctx.traps[Inexact] = True
            txt = format(disc27(*inputs)+Decimal(offset*size),"f")
        assert len(txt)==width*size
        lag = numer//(B-j)*(-1)**(D-j)*comb(D,j)
        for u in range(size):
            startpos = (size-1-u)*width
            block = txt[startpos:startpos+width]
            if block!=offset:
                assert block[0] in "45"
                acc[u] += (int(block)-mid)*lag
    neg = nnz = total = 0
    fac = factorial(D)
    constant = None
    for u,v in enumerate(acc):
        pol,rem = divmod(v,fac)
        assert not rem
        if not pol and u:
            continue
        tape = (pol+(B//2)*geom).to_bytes((D+1)*w,"little")
        for j in range(D+1):
            c = int.from_bytes(tape[j*w:(j+1)*w],"little")-B//2
            neg += (c<0)
            nnz += (c!=0)
            total += c
            if (u,j)==(0,0):
                constant = c
    assert total==disc27(*(sum(p.values()) for p in ps))
    assert constant==disc27(*anchor)>0
    print(label,"PASS" if not neg else "INCONCLUSIVE",
          "anchor Sturm=4; 27*disc nonzero/negative coefficients",nnz,neg,
          "constant",constant,"seconds",round(monotonic()-start,1),flush=True)

r,m = 9,8
start = monotonic()
certify((r,"a=7,n>=3"),direct(r,[ga(7,i,0) for i in range(8)],3+N))
ax = scaled(m,m,0,Y)
certify((r,"a>=8,n=1"),direct(r,ax,one))
for a in (1,2,6,3,5,4):
    if monotonic()-start>190:
        break
    d = m-a
    n = pts(d+1,1)+s**d*N
    certify((r,"a="+str(a),"b>="+str(d+1)),
            solve(free_rows(r,a,n,scaled(d+1,d,1,N),[upper(a,h) for h in range(d+1)])))
if monotonic()-start<180:
    certify((r,"a>=8,n>=3"),direct(r,ax,3+N))
```
