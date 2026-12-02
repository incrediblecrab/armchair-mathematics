```python
from math import comb
from functools import lru_cache
from time import monotonic
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def lin(terms,d):
    v = [0]*(d+1)
    for a,p in terms:
        if a:
            for i,z in enumerate(p):
                v[i] += a*z
    return tuple(v)

@lru_cache(None)
def Qg(d):
    # Gamma of (-1)^d (1+x+...+x^d), centered in degree d.
    return tuple((-1)**(d+i)*C(d-i,i) for i in range(d//2+1))

@lru_cache(None)
def timesQ(p,d):
    q = Qg(d)
    z = [0]*(len(p)+len(q)-1)
    for j,b in enumerate(q):
        for i,a in enumerate(p):
            z[i+j] += a*b
    return tuple(z)

@lru_cache(None)
def boolean(j):
    if not j:
        return (1,)
    return lin(((-C(j,i),timesQ(boolean(i),j-i)) for i in range(j)),j//2)

@lru_cache(None)
def circuit(b,k):
    # The lower interval on a flat containing B: U_(b-1,b) plus k coloops.
    s = b-1+k
    ordinary = [(-(C(b+k,h)-b*C(k,h-b+1)-C(k,h-b)),
                 timesQ(boolean(h),s-h)) for h in range(s)]
    full = [(-C(k,j),timesQ(circuit(b,j),k-j)) for j in range(k)]
    return lin(ordinary+full,s//2)

def corrections(r,b):
    d = (r-1)//2
    out = []
    for k in range(r-b+1):
        a = r-b-k
        terms = [(1,timesQ(circuit(b,k),a)),(-b,timesQ(boolean(b-1+k),a))]
        if a:
            terms.append((-1,timesQ(boolean(b+k),a-1)))
        out.append(lin(terms,d))
    return out

def newton(rows):
    out = []
    while len(rows)>1:
        out.append(rows[0])
        rows = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(rows,rows[1:])]
    assert not any(rows[0])
    return out

def near_vertices(r):
    s,d = r+1,(r-1)//2
    U = [timesQ(boolean(i),r-1-i) for i in range(r)]
    us = [lin(((C(n,i),p) for i,p in enumerate(U)),d)
          for n in range(s,s+2*r)]
    yield 0,newton(us[:r+1])
    for b in range(3,r+1):
        D = corrections(r,b)
        rows = []
        for i in range(2*r-b+1):
            n = s+i
            v = lin(((C(n-b,k),p) for k,p in enumerate(D)),d)
            if r==7 and n==9 and b in (3,6):
                assert us[i] == (28,2563,13725,4529)
                assert v == {3:(-15,-1408,-7544,-2482),
                             6:(-3,-332,-1972,-694)}[b]
            den = b*C(n-b,r-b)+C(n-b,r-b-1)
            rows.append(lin([(den,us[i]),(C(n,r-1),v)],d))
        yield b,newton(rows)

def euler(r):
    p = (1,)
    for m in range(1,r):
        q = [0]*(m//2+1)
        for j in range(len(q)):
            if j<len(p):
                q[j] += (j+1)*p[j]
            if j:
                q[j] += 2*(m+1-2*j)*p[j-1]
        p = tuple(q)
    return p

def weights(q,d):
    a,b = map(int,sp.fraction(q))
    return tuple(a**i*b**(d-i) for i in range(d+1))

def dot(p,w):
    return sum(a*b for a,b in zip(p,w))

t = sp.symbols("t")
start = monotonic()
tot = 0
for r in range(7,51):
    d = (r-1)//2
    E = euler(r)
    P = sp.Poly.from_list(E[::-1],t)
    ints = P.intervals(eps=sp.Rational(1,2**(r+20)))
    assert len(ints)==d and all(m==1 and h<0 for (l,h),m in ints)
    pairs = [(weights(l,d),weights(h,d)) for (l,h),_ in reversed(ints)]
    rows = [(b,k,p) for b,vs in near_vertices(r)
            for k,p in enumerate(vs) if any(p)]
    ends = min(min(p[0],p[-1]) for b,k,p in rows)
    # Test signs on BOTH sides of every Eulerian root. If successful, the
    # degree forces all roots of every mixture OUTSIDE the isolating brackets.
    bad = []
    proportional = []
    for b,k,p in rows:
        if all(z==p[0]*e for z,e in zip(p,E)):
            proportional.append((b,k))
            continue
        for j,(a,h) in enumerate(pairs):
            sgn = (-1)**j
            if min(sgn*dot(p,a),sgn*dot(p,h))<=0:
                bad.append((b,k,j+1))
    tot += len(rows)
    print("r",r,"Newton vectors",len(rows),"endpoint min",ends,
          "Eulerian-proportional",proportional[:5],
          "Eulerian bracket failures",len(bad),"first",bad[:5],flush=True)
    if bad and r<=12:
        for j in sorted({v[2] for v in bad}):
            l,h = ints[d-j][0]
            print("  failed bracket",j,str(l),str(h),
                  "by block size",sorted({b for b,k,jj in bad if jj==j}))
    if monotonic()-start>215:
        break
print("total Newton vectors",tot,"last rank",r)
```
