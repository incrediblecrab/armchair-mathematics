```python
import sympy as s
from functools import lru_cache
from collections import Counter
from math import comb, factorial, gcd, lcm
from time import monotonic

# Test actual tree inputs up to the degree of the normalized, synthetic
# even-parity obstruction. Include both parities and unequal large blocks.
t, z = s.symbols("t z")
start = monotonic()

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def path(n,k):
    return binom(n-k,k)

@lru_cache(None)
def cycle(n,k):
    return path(n,k) + binom(n-k-1,k-1)

# Put w=uABC; then A(A-x)=B(B-y)=C(C-z)=w. Lagrange inversion
# applied to A^a B^b C^c gives the following monomial transfer.
# In the differentiated coordinate j one gets the path polynomial
# of index e_j+r-2, and in the other two the cycle of index e_i+r.
def insert(f,r):
    out = Counter()
    for e,coeff in f.items():
        for j,ej in enumerate(e):
            if not ej:
                continue
            n = tuple(v+r-2*(i==j) for i,v in enumerate(e))
            w = [[(path if i==j else cycle)(ni,k)
                  for k in range(min(r-1,ni//2)+1)] for i,ni in enumerate(n)]
            for a,ca in enumerate(w[0]):
                for b in range(max(0,r-1-a-(len(w[2])-1)),min(len(w[1])-1,r-1-a)+1):
                    c = r-1-a-b
                    out[n[0]-2*a,n[1]-2*b,n[2]-2*c] += coeff*ej*ca*w[1][b]*w[2][c]
    assert all(v%r==0 for v in out.values())
    g = {k:v//r for k,v in out.items()}
    p = sum(next(iter(f)))-1
    assert sum(g.values())*(p+r+1)==sum(f.values())*(p+1)*comb(p+2*r,r)
    return g

@lru_cache(None)
def F(p):
    return insert(F(p[:-1]),p[-1]) if p else {(1,0,0):1}

def normalized(p):
    parity = sum(p)%2
    assert all(tuple(x%2 for x in e)==(1-parity,parity,parity) for e in F(p))
    return {tuple(x//2 for x in e):v for e,v in F(p).items()}

# Independent check of the Lagrange transfer against the literal series.
@lru_cache(None)
def direct(e,r):
    if not r:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i in range(3) if e[i])
    f = list(e)
    f[j] -= 1
    g = Counter()
    for k,c in direct(tuple(f),r).items():
        v = list(k)
        v[j] += 1
        g[tuple(v)] += c
    for i in range(3):
        if i!=j:
            f[i] += 1
    g.update(direct(tuple(f),r-1))
    return dict(g)

for e in [(1,0,0),(0,1,1),(3,2,0),(2,3,1),(4,1,6)]:
    for r in range(1,8):
        assert insert({e:1},r)==direct(e,r)

def variations(seq):
    return sum((a>0)!=(b>0) for a,b in zip(seq,seq[1:]))

def sturm(g):
    a,b = g.clear_denoms(convert=True)[1],g.diff().clear_denoms(convert=True)[1]
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        r = a.prem(b)
        # sign correction converts the negative pseudo-remainder to a
        # positive multiple of the negative ordinary remainder.
        sign = -1 if b.LC()>0 or (a.degree()-b.degree()+1)%2==0 else 1
        a,b = b,sign*r.primitive()[1]
    lo = variations([int(h.LC())*(-1)**h.degree() for h in seq])
    hi = variations([int(h.LC()) for h in seq])
    return lo,hi

def delta_coeffs(ev,d):
    m = d*(d-1)
    left = -(m//2)
    a = [int(ev(left+i).discriminant()) for i in range(m+1)]
    newton = []
    for k in range(m+1):
        q,rem = divmod(a[0],factorial(k))
        assert not rem
        newton.append(q)
        a = [y-x for x,y in zip(a,a[1:])]
    h = [newton[-1]]
    for k in range(m-1,-1,-1):
        v = -left-k
        h = [newton[k]+v*h[0]]+[u+v*w for u,w in zip(h,h[1:])]+[h[-1]]
    while h and not h[-1]:
        h.pop()
    pt = left+m+1
    assert sum(c*pt**j for j,c in enumerate(h))==ev(pt).discriminant()
    return h

def certify_charts(h):
    if not h or not h[0]:
        return None
    h = [a//gcd(*h) for a in h] if len(h)<4 else primitive_list(h)
    if h[0]<0:
        h = [-a for a in h]
    d = len(h)-1
    L = lcm(*(comb(d,k) for k in range(d+1)))
    scales = [L//comb(d,k) for k in range(d+1)]
    def cert(c):
        bc = [u*v for u,v in zip(c,scales)]
        # Repeated adjacent addition computes the binomial transform.
        b = []
        while bc:
            b.append(bc[0])
            bc = [u+v for u,v in zip(bc,bc[1:])]
        work = [(b,0)]
        leaves = maxdepth = 0
        while work:
            a,k = work.pop()
            if a[0]<=0 or a[-1]<=0 or k>27:
                return None
            if min(a)>=0:
                leaves += 1
                maxdepth = max(maxdepth,k)
                continue
            left,right = [],[]
            for j in range(d+1):
                left.append(a[0]<<(d-j))
                right.append(a[-1]<<(d-j))
                a = [u+v for u,v in zip(a,a[1:])]
            work.extend([(left,k+1),(right[::-1],k+1)])
        return leaves,maxdepth
    neg = [a*(-1)**j for j,a in enumerate(h)]
    certs = [cert(c) for c in (h,h[::-1],neg,neg[::-1])]
    if any(v is None for v in certs):
        return None
    return sum(a for a,b in certs),max(b for a,b in certs)

def primitive_list(h):
    g = gcd(*h)
    return [v//g for v in h]

def check(p):
    q = normalized(p)
    d = sum(p)//2
    a = [[0]*(d-j+1) for j in range(d+1)]
    for (i,j,k),c in q.items():
        a[j][k] = c
    assert a[-1]==[1]
    def ev(v):
        def horner(c):
            acc = 0
            for u in reversed(c):
                acc = acc*v+u
            return acc
        return s.Poly.from_list([horner(c) for c in reversed(a)],t)
    h = delta_coeffs(ev,d)
    if not h:
        f = ev(z).sqf_part()
        assert f.LC()==1
        h = [int(v) for v in reversed(s.Poly(f.discriminant(),z).all_coeffs())]
        ev = lambda v:s.Poly(f.as_expr().subs(z,v),t)
        d = f.degree()
    chart = certify_charts(h)
    if chart is not None:
        bounds = []
    else:
        delta = s.Poly.from_list(h[::-1],z).sqf_part()
        eps = s.Rational(1,8)
        while True:
            bounds = [ab for ab,m in delta.intervals(eps=eps)] if delta.degree() else []
            if all(a[1]<b[0] for a,b in zip(bounds,bounds[1:])):
                break
            eps /= 4
    samples = ([bounds[0][0]-1]+[(a[1]+b[0])/2 for a,b in zip(bounds,bounds[1:])]
               +[bounds[-1][1]+1]) if bounds else [0]
    counts = []
    for v in samples:
        g = ev(v)
        assert g.degree()==d and g.gcd(g.diff()).degree()==0
        lo,hi = sturm(g)
        counts.append((lo,hi))
        if lo-hi<d:
            print("UNSTABLE ACTUAL PENCIL:",p,"z",v,"coefficients",g.all_coeffs(),
                  "variations",lo,hi,flush=True)
            return False
    print("actual",p,"degree",d,"disc degree",len(h)-1,"real cuts",len(bounds),
          "Sturm",counts,"Bernstein (leaves,depth)",chart,
          "elapsed",round(monotonic()-start,1),flush=True)
    return True

def rows(p):
    q = normalized(p)
    for i in sorted({i for i,j,k in q}):
        f = s.Poly(sum(c*t**j for (k,j,l),c in q.items() if k==i),t)
        h = f.sqf_part()
        lo,hi = sturm(h)
        if lo-hi<h.degree():
            print("ROW COUNTEREXAMPLE:",p,i,f.all_coeffs(),
                  h.all_coeffs(),lo,hi,flush=True)

prefixes = [(8,3,6,5),(3,8,5,7),(15,3,1,7),(2,9,4,5,7),
            (12,3,9,2,6),(5,11,2,9,6),
            (38,3,1),(39,3,1),(17,2,11,3,7,2),(5,8,2,11,7,9,1)]
for p in prefixes:
    if monotonic()-start>235:
        break
    for obj in [p,p+(2,)]:
        if not check(obj):
            for tail in [(),(1,),(2,),(3,),(1,2),(2,1),(2,2)]:
                rows(obj+tail)
```
