```python
import sympy as sp
from math import comb
from collections import defaultdict
from time import monotonic

u = sp.Symbol("u")
R = sp.Rational
start = monotonic()

def oneblock(r):
    n, m = r//2, r-1
    L = [comb(m-a,a) for a in range(m//2+1)][::-1]
    C = [r*comb(r-a,a)//(r-a) for a in range(n+1)][::-1]
    return {(i,j): L[i]*C[j]*C[n-i-j]//r
            for i in range(len(L)) for j in range(n-i+1)}

def singleton(H,n,p):
    G = defaultdict(int)
    for (i,j),v in H.items():
        k = n-i-j
        if p == 0:
            G[i,j] += (1+2*i)*v
            if j: G[i+1,j-1] += 2*j*v
            if k: G[i+1,j] += 2*k*v
        else:
            G[i,j+1] += (1+2*k)*v
            G[i,j] += (1+2*j)*v
            if i: G[i-1,j+1] += 2*i*v
    return G

def twice_double(H,n,p):
    G = singleton(singleton(H,n,p),n+p,1-p)
    for (i,j),v in H.items():
        k = n-i-j
        G[i+1,j] += (2*p+2*(n-i))*v
        G[i,j+1] += (1+2*(n-j))*v
        G[i,j] += (1+2*(n-k))*v
    return G

def swap(H):
    return {(j,i):v for (i,j),v in H.items()}

def poly(c):
    return sp.Poly.from_list(c[::-1],u,domain=sp.ZZ)

# At (X,Y,Z)=(t,0,1), h'=DH. Interchanging X,Y targets the X=0
# failures instead. Include the failing rational pencil and nearby pencils
# on both sides of actual non-pole stationary intercepts.
def targets(H,n,center):
    d = [0]*n
    for i in range(n+1):
        a,b = H.get((i,0),0),H.get((i,1),0)
        if i: d[i-1] += i*a
        if i<n: d[i] += (n-i)*a+b
    dh = poly(d)
    f = poly([H.get((i,0),0) for i in range(n+1)])
    dh = dh.exquo(sp.gcd(dh,f))
    intervals = dh.intervals(eps=R(1,1024),inf=-4,sup=-R(1,32))
    left = [ab for ab,m in intervals if ab[0] <= center]
    right = [ab for ab,m in intervals if ab[1] >= center]
    chosen = set([center])
    for ab in left[-1:]+right[:1]:
        chosen.update(ab)
    return sorted(chosen),len(intervals)

# Homogeneous projective pencil (X,Y,Z)=(a+(b-a)u,bu,b),
# t=a/b. This is the same line as the s-pencil up to a real
# projective change. Its omitted point at infinity is real.
def pencil(H,n,t):
    a,b = int(t.p),int(t.q)
    h = []
    for i in range(n,-1,-1):
        h = [a*v for v in h]+[0]
        if len(h)>1:
            for j in range(1,len(h)):
                h[j] += (b-a)*old[j-1]
        scale = b**(n-i)
        for j in range(n-i+1):
            h[j] += scale*H.get((i,j),0)
        old = h
    return poly(h).primitive()[1]

def real_counts(f):
    deg = nr = 0
    for g,m in f.sqf_list()[1]:
        deg += g.degree()
        nr += len(g.intervals(sqf=True))
    return deg,nr

# Positive controls for the same projective transform and root counter.
for p,k in ((0,53),(1,153)):
    H = {(k,j):comb(k,j) for j in range(k+1)}
    G = twice_double(H,2*k,p)
    f = pencil(G,2*k+1,-R(1,2))
    d,h = real_counts(f)
    assert d-h == 2
    print("control",p,k,"projective squarefree degree and real count",d,h,flush=True)

# Reachable prefixes known stable before insertion: one actual maximal
# block, optionally followed by singletons. Probe both boundary mechanisms.
cases = [(32,0),(33,0),(24,12),(24,13),(64,0),(65,0),
         (40,24),(40,25),(106,0),(107,0),(64,42),(64,43),
         (160,0),(161,0),(212,0),(213,0)]
tested = total = 0
for r,k in cases:
    H = oneblock(r)
    N = r
    for _ in range(k):
        H = singleton(H,N//2,N%2)
        N += 1
    n,p = divmod(N,2)
    G = twice_double(H,n,p)
    rec = []
    for axis,h,g,center in (("Y",H,G,-R(1,2)),("X",swap(H),swap(G),-R(1,5))):
        ts,ns = targets(h,n,center)
        for t in ts:
            f = pencil(g,n+1,t)
            d,nr = real_counts(f)
            tested += 1
            total += nr
            if d != nr:
                print("REACHABLE PENCIL FAILURE",r,k,2,axis,t,d,nr,flush=True)
                badrows = []
                for i in range(n+2):
                    row = poly([G.get((i,j),0)//2 for j in range(n+2-i)])
                    if row.is_zero: continue
                    rd,rr = real_counts(row)
                    if rd != rr:
                        badrows.append((i,row.all_coeffs(),rd,rr))
                print("row failures",badrows,flush=True)
                raise SystemExit
        rec.append((axis,ns,len(ts),tuple(ts) if r==32 else None))
    print("prefix (r, trailing ones)",(r,k),"stationary intercepts, pencils",rec,
          "cumulative pencils, distinct real roots",tested,total,flush=True)
    if monotonic()-start > 205:
        break
```
