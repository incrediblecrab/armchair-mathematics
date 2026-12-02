```python
from math import comb, cos, pi, factorial
from sympy import primerange

N = 24

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def gamma(h):
    n, g = len(h)-1, []
    for i in range(n//2+1):
        g.append(h[i]-sum(z*C(n-2*k,i-k) for k,z in enumerate(g)))
    return g

# Bound the coefficient 1-norm before using signed Kronecker substitution in p.
norm = [1]
maxnorm = 1
for n in range(1,N+1):
    norm.append(1+sum((j+1)*C(n,j)*norm[n-j] for j in range(1,n+1)))
    cut = 1+sum((j+1)*(C(n,j)+2*C(n-1,j)+3*C(n-2,j))*norm[n-j]
                for j in range(1,n+1))
    g = []
    for i in range((n-1)//2+1):
        g.append(cut+sum(z*C(n-1-2*k,i-k) for k,z in enumerate(g)))
    maxnorm = max(maxnorm,max(g))
bits = maxnorm.bit_length()+2
B = 1 << bits

def decode(z):
    a = []
    while z:
        c = z % B
        if c >= B//2:
            c -= B
        a.append(c)
        z = (z-c) >> bits
    return a

def interval(n, counts, pg):
    diff = [0]*(n+2)
    for j in range(1,n+1):
        w = (-1)**(j+1)*counts[j]
        for k,c in enumerate(pg[n-j]):
            z = w*c
            diff[k] += z
            diff[k+j+1] -= z
    a, s = [], 0
    for z in diff[:n+1]:
        s += z
        a.append(s)
    a[n] += (-1)**n
    assert a[n] == 0 and a[:n] == a[:n][::-1]
    return a[:n]

G, pg = [[1]], [[1]]
for n in range(1,N+1):
    a = G[-1]+[0]
    G.append([a[j-1]+(a[j] << (bits*j)) for j in range(n+1)])
    pg.append(interval(n,G[n],pg))

def endpoints(r):
    b, k = G[r-1]+[0], G[r-2]+[0,0]
    out = []
    for t in (0,B-1):
        counts = [x-t*y+(t-1)*z for x,y,z in zip(G[r],b,k)]
        out.append([decode(z) for z in gamma(interval(r,counts,pg))])
    return out

def value_poly(g, a, b, offset, s):
    # s*b^m*Gamma(-a*(p-offset)/b), as an integer polynomial in p.
    m = len(g)-1
    f = [0]*max(i+len(h) for i,h in enumerate(g))
    for i,h in enumerate(g):
        for j in range(i+1):
            w = s*(-a)**i*b**(m-i)*C(i,j)*(-offset)**(i-j)
            if w:
                for k,v in enumerate(h):
                    f[k+j] += w*v
    while f and not f[-1]:
        f.pop()
    return f

for name,g in zip(("t=0","t=p-1"),endpoints(7)):
    for a,b,off,s in ((1,3,1,-1),(1,1,0,1)):
        f = value_poly(g,a,b,off,s)
        shifted = [sum(f[i]*comb(i,k)*2**(i-k) for i in range(k,len(f)))
                   for k in range(len(f))]
        print("rank 7",name,"signed evaluation", (s,a,b,off),
              "degree, constant, minimum coefficient in p-2:",
              len(shifted)-1,shifted[0],min(shifted),flush=True)

def at(f,p):
    z = 0
    for a in reversed(f):
        z = z*p+a
    return z

def uniform_sign(f,p):
    # Nonnegative Horner prefixes at p guarantee they are nondecreasing
    # and nonnegative throughout [p,infinity), by induction on the prefix.
    z = 0
    for a in reversed(f):
        z = z*p+a
        if z < 0:
            return False
    return z > 0

def shrink(b):
    if min(b)>=0:
        return [1]
    if max(b)<=0:
        return [-1]
    return b

def halve(b):
    if len(b)==1:
        return b,b[0],b
    l,r = [],[]
    for k in range(len(b)-1,-1,-1):
        l.append(b[0]<<k)
        r.append(b[-1]<<k)
        b = [v+w for v,w in zip(b,b[1:])]
    return shrink(l),int(l[-1]>0)-int(l[-1]<0),shrink(r[::-1])

def finite_certificate(gs,p):
    m = len(gs[0])-1
    gs = [[at(h,p) for h in g] for g in gs]
    if any(g[0]<=0 or g[-1]<=0 for g in gs):
        return False
    if m<=1:
        return True
    b = [(-p)**j*(factorial(m)//C(m,j)) for j in range(m+1)]
    a,c = ([u*w for u,w in zip(g,b)] for g in gs)
    L = 1<<40
    signs,work = {0:1,L:(-1)**m},[(0,L,a,c)]
    for depth in range(40):
        new = []
        for lo,hi,a,c in work:
            mid = (lo+hi)//2
            al,sa,ar = halve(a)
            cl,sc,cr = halve(c)
            if sa and sa==sc:
                signs[mid]=sa
            if len(al)>1 or len(cl)>1:
                new.append((lo,mid,al,cl))
            if len(ar)>1 or len(cr)>1:
                new.append((mid,hi,ar,cr))
        vals = [v for k,v in sorted(signs.items())]
        if sum(a!=b for a,b in zip(vals,vals[1:]))==m:
            return True
        work = new
    return False

# Propose rational separators from path-polynomial roots. Floating point
# only chooses the numerators: every subsequent sign test is over Z.
for r in list(range(2,6))+list(range(13,N+1)):
    gs = endpoints(r)
    m = (r-1)//2
    b = 1<<30
    nodes = [round(b/(4*cos(k*pi/(r-1))**2)) for k in range(1,m)]
    fs = [h for g in gs for h in (g[0],g[-1])]
    fs += [value_poly(g,a,b,0,(-1)**k)
           for k,a in enumerate(nodes,1) for g in gs]
    assert all(f and f[-1]>0 for f in fs)
    lo,hi = 1,2
    while not all(uniform_sign(f,hi) for f in fs):
        hi *= 2
    while hi-lo>1:
        mid=(hi+lo)//2
        if all(uniform_sign(f,mid) for f in fs):
            hi=mid
        else:
            lo=mid
    small = list(map(int,primerange(2,min(hi,8193))))
    failed = []
    for p in small:
        if not all(at(f,p)>0 for f in fs) and not finite_certificate(gs,p):
            failed.append(p)
    print("rank",r,"uniform common-sign certificate for all p >=",hi,
          "smaller primes tested",len(small),"unresolved",failed,
          "all primes covered",hi<=8193 and not failed,flush=True)
```
