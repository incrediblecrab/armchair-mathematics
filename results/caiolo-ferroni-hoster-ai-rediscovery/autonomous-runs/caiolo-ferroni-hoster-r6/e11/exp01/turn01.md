```python
from math import comb, gcd
from functools import cache, reduce
from fractions import Fraction as F
import sympy as sp

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def addblock(dst, src, gap, scale, length):
    # Add scale * src * (1+x+...+x^(length-1)).
    for i, a in enumerate(src):
        v = scale * a
        for j in range(i, i + length):
            dst[j] += v

@cache
def boolean_aug(h):
    if h == 0:
        return (1,)
    p = [0]*(h+1)
    for i in range(h):
        e = h-i
        addblock(p, boolean_aug(i), e, (-1)**(e+1)*C(h,i), e+1)
    return tuple(p)

@cache
def circuit_aug(c, j):
    # Bottom-to-top entry of K^{-1} on U_{c-1,c} direct sum B_j.
    h = c-1+j
    if c == 1:
        return boolean_aug(j)
    p = [0]*(h+1)
    for a in range(c-1):
        for b in range(j+1):
            e = h-a-b
            addblock(p, boolean_aug(a+b), e,
                     (-1)**(e+1)*C(c,a)*C(j,b), e+1)
    for b in range(j):
        e = j-b
        addblock(p, circuit_aug(c,b), e, (-1)**(e+1)*C(j,b), e+1)
    assert p == p[::-1]
    return tuple(p)

def gamma(p):
    rem = list(p)
    d = len(rem)-1
    g = []
    for j in range(d//2+1):
        a = rem[j]
        g.append(a)
        for i in range(d-2*j+1):
            rem[i+j] -= a*C(d-2*j,i)
    assert not any(rem)
    return tuple(g)

@cache
def single(r,n,c):
    # c=0 denotes uniform. K^{-1}V at the top equals the sum over
    # proper flats of F* times (V_e-K_e)=(-1)^(e+1)[e]_x.
    p = [0]*r
    for i in range(r):
        e = r-i
        count = C(n,i)
        if c:
            count -= c*C(n-c,i-c+1) + C(n-c,i-c)
        if count:
            addblock(p,boolean_aug(i),e,(-1)**(e+1)*count,e)
        if c and i >= c-1:
            j = i-c+1
            addblock(p,circuit_aug(c,j),e,(-1)**(e+1)*C(n-c,j),e)
    return gamma(p)

def flag_gamma(r,n,circuits):
    # Independent computation: enumerate flats of the specified rank
    # oracle, count flags, then apply subset inversion and Theorem 4.9.
    E = (1<<n)-1
    def rk(X):
        return min(r,X.bit_count()-int(any(X&c == c for c in circuits)))
    flats = [[] for _ in range(r+1)]
    for X in range(E+1):
        a = rk(X)
        if all(rk(X | (1<<j)) > a for j in range(n) if not (X>>j)&1):
            flats[a].append(X)
    beta = []
    for T in range(1<<(r-1)):
        cnt = {flats[0][0]:1}
        for i in range(1,r):
            if (T>>(i-1))&1:
                cnt = {X:sum(v for Y,v in cnt.items() if Y&X == Y)
                       for X in flats[i]}
        beta.append(sum(cnt.values()))
    for i in range(r-1):
        for T in range(len(beta)):
            if (T>>i)&1:
                beta[T] -= beta[T^(1<<i)]
    g = [0]*((r-1)//2+1)
    for S in range(1<<(r-2)):
        if not (S & (S<<1)):
            g[S.bit_count()] += beta[(len(beta)-1)^S]
    return tuple(g)

for r,n,cs in [(5,7,()),(5,7,(1,)),(5,7,(7,120)),
               (6,9,(15,240)),(6,9,(31,481,358))]:
    if any((a|b).bit_count()<r+2 for i,a in enumerate(cs) for b in cs[i+1:]):
        continue
    g = single(r,n,0)
    pred = tuple(v+sum(single(r,n,c.bit_count())[i]-v for c in cs)
                 for i,v in enumerate(g))
    brute = flag_gamma(r,n,cs)
    assert brute == pred, (r,n,cs,pred,brute)
    print("flag check",r,n,cs,brute)

def endpoints(r,k):
    n = r+k
    G = single(r,n,0)
    row = [G]
    for c in range(1,r+1):
        g = single(r,n,c)
        a,b = C(n,k-1),C(n-c,k-1)
        p = tuple(b*u+a*(v-u) for u,v in zip(G,g))
        div = reduce(gcd,p)
        row.append(tuple(v//div for v in p))
    return row

def brackets(p):
    z = sp.Symbol("z")
    q = sp.Poly.from_list([v*(-1)**i for i,v in reversed(list(enumerate(p)))],z)
    if min(p[0],p[-1]) <= 0 or q.degree()!=len(p)-1:
        return None
    roots = q.intervals(eps=sp.Rational(1,10**9))
    if len(roots)!=q.degree() or any(m!=1 or a<=0 for (a,b),m in roots):
        return None
    return [(F(a),F(b)) for (a,b),m in roots]

def interior(a,b):
    if not a<b:
        return None
    for q in range(1,10001):
        h = a.numerator*q//a.denominator+1
        if h < b*q:
            return F(h,q)
    return (a+b)/2

def ev(p,z):
    a,b = -z.numerator,z.denominator
    v = 0
    for i in range(len(p)-1,-1,-1):
        v = v*a+p[i]*b**(len(p)-1-i)
    return v

def separators(rows):
    boxes = [brackets(p) for p in rows]
    bad = [i for i,b in enumerate(boxes) if b is None]
    if bad:
        return None,("non-strictly-positive-rooted in z",bad)
    nodes = []
    for j in range(len(rows[0])-2):
        a,i = max((b[j][1],i) for i,b in enumerate(boxes))
        b,h = min((v[j+1][0],i) for i,v in enumerate(boxes))
        z = interior(a,b)
        if z is None:
            return None,("gap",j+1,"endpoints",i,h,"boundaries",str(a),str(b))
        assert all((-1)**(j+1)*ev(p,z)>0 for p in rows)
        nodes.append(z)
    return nodes,None

passed = total = 0
failures = []
for r in range(5,21):
    allrows = []
    badrow = []
    for k in range(2,9):
        row = endpoints(r,k)
        nodes,err = separators(row)
        total += len(row)
        if err:
            failures.append((r,k,err))
            badrow.append((k,err))
        else:
            passed += 1
        allrows.extend(row)
        if (r,k) == (5,2):
            print("r=5 k=2, primitive endpoints (uniform first):",row,"nodes",nodes)
    if badrow:
        print("rank",r,"failures",badrow,flush=True)
    else:
        nodes,err = separators(allrows)
        print("rank",r,"7/7 passed; across k:",[str(x) for x in nodes]
              if nodes is not None else err,flush=True)
print("passed parameter pairs",passed,"/112; endpoint polynomials tested",total,
      "; failures",len(failures))
```
