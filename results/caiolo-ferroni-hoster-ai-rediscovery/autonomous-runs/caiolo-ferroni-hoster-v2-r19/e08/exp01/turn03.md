```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from collections import defaultdict

# Can a known polynomial supply the same separators for every realizable
# line histogram? Test the roots of A_{r-1}, and independently those of
# H*_{U_{r-1,n-1}}, in the gamma variable, with rational enclosures.
N = 76
bits = N + factorial(N).bit_length() + 2
X = 1 << bits
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]

def rk(a,b):
    return min(3,min(2,a)+b)

@cache
def cyclic(a,b):
    s = rk(a,b)
    return (not a or rk(a-1,b)==s) and (not b or rk(a,b-1)==s)

@cache
def packed(a,b):
    s = rk(a,b)
    if a and rk(a-1,b)<s:
        return packed(a-1,b)
    if b and rk(a,b-1)<s:
        return packed(a,b-1)
    r = a+b-s
    if not r:
        return 1
    w = [0]*(r+1)
    for u in range(a+1):
        for v in range(b+1):
            if (u!=a or v!=b) and cyclic(u,v):
                j = r-u-v+rk(u,v)
                w[j] += C[a][u]*C[b][v]*packed(u,v)
    h = (-1)**r*((X-1) << (bits*r))
    for j,c in enumerate(w):
        if c:
            h += (-1)**(j+1)*((c << (bits*(j+1)))-c)
    q,rem = divmod(h,X-1)
    assert not rem
    return q

@cache
def gamma(a,b):
    h = packed(a,b)
    D = max(0,a+b-rk(a,b)-1)
    p = [(h >> (bits*i)) & (X-1) for i in range(D+1)]
    assert p==p[::-1] and h >> (bits*(D+1)) == 0
    g = []
    for i in range(D//2+1):
        g.append(p[i])
        for j,c in enumerate(C[D-2*i]):
            p[i+j] -= g[-1]*c
    assert not any(p)
    return tuple(g)

@cache
def eul(r):
    if r==1:
        return (1,)
    p = eul(r-1)+(0,)
    return tuple((i+1)*p[i]+(2*(r-2*i)*p[i-1] if i else 0)
                 for i in range((r-1)//2+1))

def ev(p,t):
    a,b = -t.numerator,t.denominator
    y,B = p[-1],1
    for c in reversed(p[:-1]):
        B *= b
        y = a*y + B*c
    return y

def brackets(ref,n):
    d = len(ref)-1
    if not d:
        return []
    ts = sorted({Fraction(j,8)*Fraction(2)**e
                 for e in range(-n-4,2*n.bit_length()+3) for j in range(8,16)})
    left,sign,out = Fraction(0),1,[]
    for right in ts:
        v = ev(ref,right)
        s = (v>0)-(v<0)
        if not s:
            continue
        if s != sign:
            out.append((left,right,sign))
        left,sign = right,s
    assert len(out)==d, (n,d,len(out))
    return out

def refine(ref,left,right,sign,steps):
    for _ in range(steps):
        if left==right:
            break
        t = (left+right)/2
        y = ev(ref,t)
        if not y:
            return t,t
        if (y>0)==(sign>0):
            left=t
        else:
            right=t
    return left,right

def monomial_bounds(d,left,right):
    b = max(left.denominator,right.denominator)  # all endpoints dyadic
    a = left.numerator*(b//left.denominator)
    c = right.numerator*(b//right.denominator)
    lo,hi = [],[]
    for i in range(d+1):
        y,Y = (-a)**i*b**(d-i),(-c)**i*b**(d-i)
        lo.append(min(y,Y))
        hi.append(max(y,Y))
    return lo,hi

def extrema(p,L,H):
    lo = hi = 0
    for c,l,h in zip(p,L,H):
        if c>=0:
            lo+=c*l
            hi+=c*h
        else:
            lo+=c*h
            hi+=c*l
    return lo,hi

def test(n,U,D,rows,ref):
    if any(min(den*U[i]+den*D[l][i]+num*D[k][i] for i in (0,-1))<=0
           for den,l,k,num in rows):
        return ("endpoint",)
    d = len(U)-1
    for i,(left,right,sgn) in enumerate(brackets(ref,n),1):
        for steps in (64,96,160):
            left,right = refine(ref,left,right,sgn,steps)
            L,H = monomial_bounds(d,left,right)
            sign = (-1)**i
            if sign<0:
                L,H = [-x for x in H],[-x for x in L]
            ulo,uhi = extrema(U,L,H)
            bounds = {l:extrema(p,L,H) for l,p in D.items()}
            undecided = False
            for den,l,k,num in rows:
                if den*(ulo+bounds[l][0])+num*bounds[k][0] > 0:
                    continue
                if den*(uhi+bounds[l][1])+num*bounds[k][1] < 0:
                    return ("wrong sign",i,(den,l,k,num))
                undecided = True
            if not undecided:
                break
        else:
            return ("undecided",i)
    return ("pass",)

results = defaultdict(list)
details = {}
rowcount = 0
for n in range(6,N+1):
    U = gamma(0,n)
    D = {0:(0,)*len(U)}
    D.update({l:tuple(v-u for u,v in zip(U,gamma(l,n-l))) for l in range(3,n)})
    mid=(n+1)//2
    rows=[(1,0,0,0)]+[(C[k][2],0,k,C[n][2]) for k in range(3,mid+1)]
    for l in range(mid+1,n):
        rows.append((1,l,0,0))
        rows.extend((C[k-1][2],l,k,C[n-l][2]) for k in range(3,n-l+2))
    rowcount+=len(rows)
    for name,ref in (("Boolean rank r-1",eul(n-4)),("uniform rank r-1 corank 3",gamma(0,n-1))):
        out=test(n,U,D,rows,ref)
        results[name,out[0]].append(n)
        if out[0]!="pass":
            details.setdefault((name,out[0]),(n,out))
    if n%12==0:
        print("through",n,flush=True)
print("family vertices per reference:",rowcount)
for key,ns in results.items():
    print(key,ns,"first exception details",details.get(key))
print("Explicit PG(2,8)*, n=73: constant, next gamma coefficient, leading gamma coefficient")
g=tuple(u+73*(v-u) for u,v in zip(gamma(0,73),gamma(9,64)))
print(g[0],g[1],g[-1])
```
