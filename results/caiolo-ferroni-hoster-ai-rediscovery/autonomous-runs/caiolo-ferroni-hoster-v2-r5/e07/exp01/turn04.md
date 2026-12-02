```python
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
from time import monotonic
from sympy import ZZ
from sympy.polys.euclidtools import dup_discriminant

@cache
def Q(n,k,q):
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

@cache
def span(j,k,s):
    N=(s**j-1)//(s-1)
    if k<j or k>N: return 0
    return comb(N,k)-sum(Q(j,h,s)*span(h,k,s) for h in range(j))

@cache
def adm(j,k,e,s):
    return sum(Q(j,h,s)*span(h,k,s) for h in range(max(0,k-e+1),min(k,j)+1))

@cache
def L(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))

def rows(n):
    return [[0]*(i//2+1) for i in range(n)]

def add(row,p,m):
    for i,c in enumerate(p): row[i]+=c*m

def finish(R,dual):
    n=len(R)
    g=[0]*((n-dual)//2+1)
    for h,p in enumerate(R):
        d=n-h
        for j,c in enumerate(L(d-dual)):
            z=c if d%2 else -c
            for i,v in enumerate(p): g[i+j]+=z*v
    return tuple(g)

@cache
def lower(f,k,q):
    if not f+k: return (1,)
    R=rows(f+k)
    for p in range(f+1):
        for h in range(k+1):
            if (p,h)!=(f,k):
                add(R[p+h],lower(p,h,q),Q(f,p,q)*comb(k,h))
    return finish(R,0)

def gamma(a,b,q,s):
    U=[]
    for j in range(b+1):
        R=rows(a+j)
        for f in range(a):
            cf=Q(a,f,q)
            for k in range(a+j-f):
                m=adm(j,k,a-f,s)
                if m: add(R[f+k],lower(f,k,q),cf*m)
        for h,p in enumerate(U): add(R[a+h],p,Q(j,h,s))
        U.append(finish(R,int(j==b)))
    return U[-1]

def trim(c):
    c=list(c)
    while c and not c[-1]: c.pop()
    return tuple(c)

def interp(vals):
    # Input P(0),...,P(d); output ascending monomial coefficients, including zeros.
    col=list(vals)
    n=len(col)
    c=[]
    while col and any(col):
        x,r=divmod(col[0],factorial(len(c)))
        assert not r
        c.append(x)
        col=[v-u for u,v in zip(col,col[1:])]
    z=[]
    for j in reversed(range(len(c))):
        z=([c[j]-j*z[0]]+[x-j*y for x,y in zip(z,z[1:])]+[z[-1]]
           if z else [c[j]])
    return tuple(z+[0]*(n-len(z)))

def horner(c,x):
    z=0
    for v in reversed(c): z=z*x+v
    return z

def symbolic(a,b):
    # Coordinates X=q-2,Y=s-2. No digit packing.
    # A flag below a first-type flat costs <=binom(f,2) in q, plus f(a-f).
    # In a j-flat, adm(j,k,e,s) costs <=k(j-1) in s: in the span
    # inversion term l<=h<=min(k,j), the Gaussian and Mobius factors
    # cost h(j-h)+l(h-l)+binom(h-l,2) <= k(j-l).
    # Flags from j up to b cost <=(b-j)(b-1).
    dq,ds=comb(a,2),(b-1)*(a+b-1)
    K=factorial(a+b-1)
    sample=[[gamma(a,b,x+2,y+2) for y in range(ds+1)] for x in range(dq+1)]
    H=[]
    for i in range(len(sample[0][0])):
        ys=[interp([K*v[i] for v in row]) for row in sample]
        # H[i][h][p] = [Y^h X^p] K*g_i.
        P=[trim(interp(col)) for col in zip(*ys)]
        while P and not P[-1]: P.pop()
        H.append(P)
    c=gcd(*(z for P in H for row in P for z in row))
    H=[tuple(tuple(z//c for z in row) for row in P) for P in H]
    assert [c*horner([horner(row,dq+1) for row in P],ds+1) for P in H]==[
        K*v for v in gamma(a,b,dq+3,ds+3)]
    return H

def disc_at(c):
    assert c[-1]
    if len(c)==3:
        a,b,d=c
        return b*b-4*a*d
    if len(c)==4:
        a,b,d,e=c
        return b*b*d*d-4*a*d**3-4*b**3*e-27*a*a*e*e+18*a*b*d*e
    return int(dup_discriminant(c[::-1],ZZ))

def discriminant_table(H):
    m=len(H)-1
    dq=(2*m-2)*max(len(row)-1 for P in H for row in P)
    ds=(2*m-2)*max(len(P)-1 for P in H)
    cols=[]
    for x in range(dq+1):
        R=[tuple(horner(row,x) for row in P) for P in H]
        vals=[disc_at([horner(c,y) for c in R]) for y in range(ds+1)]
        cols.append(interp(vals))
    T=[trim(interp(col)) for col in zip(*cols)]
    while T and not T[-1]: T.pop()
    x,y=dq+2,ds+3
    assert horner([horner(row,x) for row in T],y)==disc_at([
        horner([horner(row,x) for row in P],y) for P in H])
    return T

def translate(c,d):
    z=[]
    for w in reversed(c):
        z=([w+d*z[0]]+[x+d*y for x,y in zip(z,z[1:])]+[z[-1]]
           if z else [w])
    return z

def slice_X(P,x):
    return [horner(row,x) for row in P]

def slice_Y(P,y):
    width=max(map(len,P))
    return [horner([row[k] if k<len(row) else 0 for row in P],y) for k in range(width)]

def translate2(P,x,y):
    cols=[translate(row,x) for row in P]
    width=max(map(len,cols))
    return [translate([row[k] if k<len(row) else 0 for row in cols],y) for k in range(width)]

def pos1(c):
    return c[0]>0 and all(v>=0 for v in c)

def pos2(P):
    return bool(P[0]) and P[0][0]>0 and all(v>=0 for row in P for v in row)

def positive_quadrant(P):
    if pos2(P): return ("continuous",0)
    # If shifting is necessary, certify the outer quadrant, every integer
    # line in the two strips, and enumerate all remaining integer points.
    for d in (1,2,4,8,16,32):
        if not pos2(translate2(P,d,d)): continue
        if not all(pos1(translate(slice_X(P,j),d)) and
                   pos1(translate(slice_Y(P,j),d)) for j in range(d)): continue
        if all(horner(slice_X(P,j),k)>0 for j in range(d) for k in range(d)):
            return ("integer strips",d)
    return ("unresolved",-1)

start=monotonic()
certs=Counter()
strip_examples=[]
unresolved=[]
largest=None
for r in range(5,16):
    for a in range(2,r-1):
        b=r-a
        H=symbolic(a,b)
        T=discriminant_table(H)
        statuses=[positive_quadrant(P) for P in (H[0],H[-1],T)]
        nz=sum(v!=0 for row in T for v in row)
        size=(max(map(len,T))-1,len(T)-1,nz)
        if all(t[0]=="continuous" for t in statuses):
            certs["continuous quadrant"]+=1
        elif all(t[0]!="unresolved" for t in statuses):
            # A positive discriminant on disconnected integer points alone is
            # not enough. Each unbounded strip line connects to the quadrant.
            # Check one seed there and all exceptional integer grid points.
            from sympy import Poly, symbols, oo
            t=symbols('t')
            d=max(v for method,v in statuses)
            for x,y in [(d,d)]+[(j,k) for j in range(d) for k in range(d)]:
                p=Poly.from_list([horner(slice_X(P,x),y) for P in H[::-1]],t)
                assert p.degree()==len(H)-1 and p.count_roots(-oo,0)==len(H)-1
            certs["integer quadrant"]+=1
            strip_examples.append((a,b,statuses))
        else:
            unresolved.append((a,b,statuses,size))
        if largest is None or nz>largest[0]:
            largest=(nz,(a,b),size,statuses,T[0][0])
        if monotonic()-start>210: break
    print("through (a,b)",(a,b),"certificate counts",dict(certs),
          "unresolved",len(unresolved),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210: break
print("largest disc table: support size, pair, (q-degree,s-degree,support), statuses, constant",
      largest)
print("strip exceptions",strip_examples[:8],"first unresolved",unresolved[:12])
```
