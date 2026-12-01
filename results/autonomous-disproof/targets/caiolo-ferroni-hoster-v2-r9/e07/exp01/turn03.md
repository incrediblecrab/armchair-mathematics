```python
from functools import cache
from math import comb, factorial, gcd, lcm, prod
from decimal import Decimal, localcontext, Inexact
from sympy import QQ
from sympy.polys.rings import ring

# All-parameter test in truncation ranks 7 and 8: the gamma polynomial
# is cubic, so positive coefficients and a positive discriminant suffice.
R,Q,S,Y,N = ring("Q,S,Y,N", QQ)
q,s = Q+2,S+2
one,zero = R.one,R.zero

@cache
def pts(f,side):
    return sum(((q,s)[side]**j for j in range(f)),zero)

@cache
def ga(n,k,side):
    if k<0 or k>n:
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

def scaled(p,d,side):
    v = (q,s)[side]
    return [prod((p-pts(j,side) for j in range(i)),start=one)
            *prod((v**(j-1)*pts(j,side) for j in range(i+1,d+1)),start=one)
            for i in range(d+1)]

def rows(r):
    return [[zero]*(j//2+1) for j in range(r)]

def add(row,p,c):
    if c:
        for j,v in enumerate(p):
            row[j] = row[j]+v*c

def solve(sr,inv=False):
    prev,cur = (),()
    for row in sr:
        p = row.copy()
        for j,c in enumerate(cur):
            p[j] = p[j]-c
        for j,c in enumerate(prev):
            p[j+1] = p[j+1]-c
        prev,cur = cur,p
    if inv:
        cur = cur+[zero]*(len(sr)//2+1-len(cur))
        for j,c in enumerate(prev):
            cur[j+1] = cur[j+1]+c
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

def integral(g):
    den = lcm(*(int(c.denominator) for p in g for c in p.values()))
    ps = [{m:int(c*den) for m,c in p.items()} for p in g]
    content = gcd(*(c for p in ps for c in p.values()))
    return [{m:c//content for m,c in p.items()} for p in ps]

def disc3(a,b,c,d):
    # Three times the discriminant of a+b*t+c*t^2+d*t^3.
    return 4*(b*b-3*a*c)*(c*c-3*b*d)-(b*c-9*a*d)**2

def certificate(label,g):
    ps = integral(g)
    origin = (0,0,0,0)
    coeff_ok = all(p.get(origin,0)>0 and min(p.values())>=0 for p in ps)
    # Exact Kronecker substitution. Decimal here is a fast integer multiplier:
    # each variable is a power of 10, precision exceeds the entire output
    # length, and inexact arithmetic traps. No sampling or root approximation.
    rad = [1+4*max(m[j] for p in ps for m in p) for j in range(4)]
    strides = [prod(rad[:j]) for j in range(4)]
    slots = prod(rad)
    L = max(sum(map(abs,p.values())) for p in ps)
    # l1 norm of 3*disc <= 162*L^4, hence no coefficient can cross a slot.
    width = len(str(162*L**4))+1
    blank = "0"*width
    offset = "5"+"0"*(width-1)
    def packed(p):
        cs = {sum(u*v for u,v in zip(m,strides)):c for m,c in p.items()}
        def part(sign):
            indices = [i for i,c in cs.items() if sign*c>0]
            if not indices:
                return Decimal(0)
            end = max(indices)
            chunks = [blank]*(end+1)
            for i in indices:
                chunks[end-i] = str(sign*cs[i]).zfill(width)
            return Decimal("".join(chunks))
        return part(1)-part(-1)
    with localcontext() as ctx:
        ctx.prec = slots*width+10
        ctx.Emax = max(ctx.Emax,ctx.prec+10)
        ctx.traps[Inexact] = True
        value = disc3(*(packed(p) for p in ps))
        txt = format(value+Decimal(offset*slots),"f")
    assert len(txt)==slots*width
    lead = txt[::width]
    assert set(lead)<={"4","5"}
    negative = lead.count("4")
    const = int(txt[-width:])-int(offset)
    assert const == disc3(*(p.get(origin,0) for p in ps))
    nonzero = sum(txt[j:j+width]!=offset for j in range(0,len(txt),width))
    # Check extraction independently: summing the extracted coefficients is
    # evaluation at (1,1,1,1), directly comparable with the univariate cubic.
    total = sum(int(txt[j:j+width])-int(offset) for j in range(0,len(txt),width))
    assert total == disc3(*(sum(p.values()) for p in ps))
    print(label, "PASS" if coeff_ok and negative==0 and const>0 else "INCONCLUSIVE",
          "gamma coeffwise positive-orthant check",coeff_ok,
          "3*disc nonzero/negative monomials",nonzero,negative,
          "constant",const,flush=True)
    if negative:
        idx = slots-1-lead.index("4")
        print("negative coefficient at",tuple(idx//v%u for v,u in zip(strides,rad)),
              flush=True)

assert disc3(6,11,6,1)==12
for r in (7,8):
    m = r-1
    for a in range(1,m-1):
        d = m-a
        n = pts(d+1,1)+N
        g = solve(free_rows(r,a,n,scaled(n,d,1),[upper(a,h) for h in range(d+1)]))
        certificate((r,"a="+str(a),"b>="+str(d+1)),g)
    a = m-1
    certificate((r,"a="+str(a),"n>=3"),
                direct(r,[ga(a,i,0) for i in range(a+1)],3+N))
    ax = scaled(pts(m,0)+Y,m,0)
    for n,name in [(one,"n=1"),(3+N,"n>=3")]:
        certificate((r,"a>="+str(m),name),direct(r,ax,n))
```
