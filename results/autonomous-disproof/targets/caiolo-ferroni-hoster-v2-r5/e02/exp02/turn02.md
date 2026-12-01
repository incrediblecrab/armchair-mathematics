```python
from math import comb
from functools import cache
import sympy as s

t, m = s.symbols("t m")

@cache
def euler(n):
    if n == 0:
        return (1,)
    a = euler(n-1) + (0,)
    return tuple((j+1)*a[j] + (n-j)*(a[j-1] if j else 0) for j in range(n))

def uniform(r, p, aug=False):
    d = r-1 + int(aug)
    h = [comb(p-1, r-1)] + [0]*d
    for j in range(d):
        w = comb(p,j)*comb(p-j-1,r-j-1)
        for k, v in enumerate(euler(j)):
            for i in range(1, d-j+1):
                h[k+i] += w*v
    return h

def gamma(h):
    h = list(h)
    d = len(h)-1
    g = []
    for j in range(d//2+1):
        g.append(h[j])
        for k in range(d-2*j+1):
            h[j+k] -= g[-1]*comb(d-2*j,k)
    assert not any(h)
    return g

@cache
def chains(mask, n):
    if not mask:
        return 1
    k = mask.bit_length()
    return comb(n,k)*chains(mask ^ (1 << (k-1)), k)

def flags(r,p,z):
    b = 1 << (r-2)
    f = [chains(i,p) for i in range(2*b)]
    for i in range(b):
        f[b+i] += z*(chains(i,r)-r*chains(i,r-1))
    for j in range(r-1):
        bit = 1 << j
        for i in range(2*b):
            if i & bit:
                f[i] -= f[i^bit]
    g = [0]*((r+1)//2)
    for i in range(b):
        if not (i & (i<<1)):
            g[i.bit_count()] += f[2*b-1-i]
    return g

def poly(a):
    return s.Poly.from_list(a[::-1],t,domain=s.ZZ)

def variations(values):
    signs = [s.sign(v) for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    q = g.sqf_part().to_field()
    seq = q.sturm()
    return (variations([h.LC()*(-1)**h.degree() for h in seq]),
            variations([h.eval(0) for h in seq]), q.degree())

def cuts(gs,d):
    rows = [g.intervals(eps=s.Rational(1,10**7)) for g in gs]
    if any(len(row)!=d or any(k!=1 or b>=0 for (a,b),k in row) for row in rows):
        return None
    out = []
    for j in range(d-1):
        lo = max(row[j][0][1] for row in rows)
        hi = min(row[j+1][0][0] for row in rows)
        if lo >= hi:
            return None
        for den in range(1,1001):
            cut = s.Rational(s.ceiling(hi*den)-1, den)
            if cut > lo:
                break
        else:
            cut = (hi+lo)/2
        out.append(cut)
    for g in gs:
        values = [g.LC()*(-1)**d] + [g.eval(c) for c in out+[0]]
        assert variations(values)==d
    return out

total = 0
for r in (7,9,11,13):
    d = (r-1)//2
    delta = [a-r*b for a,b in zip(uniform(r-1,r,True),uniform(r-1,r-1,True))]
    assert delta == [-a for a in euler(r)]
    B = gamma(delta)
    print("rank",r,"gamma slope",B,flush=True)
    endpoints = []
    for p in (17,23,31):
        M = comb(p,r)//p
        assert M*r == comb(p-1,r-1)
        total += M+1
        A = gamma(uniform(r,p))
        def coeff(z):
            return [a+z*b for a,b in zip(A,B)]
        assert A == flags(r,p,0) and coeff(M) == flags(r,p,M)
        endpoints.extend([poly(A),poly(coeff(M))])

        # The discriminant of a degree-d pencil has parameter degree <= 2d-2.
        pts = [(z,poly(coeff(z)).discriminant()) for z in range(2*d-1)]
        assert all(coeff(z)[-1] for z,_ in pts)
        D = s.Poly(s.interpolate(pts,m),m,domain=s.ZZ)
        assert D.eval(M) == endpoints[-1].discriminant()
        L = s.Poly(A[-1]+m*B[-1],m)
        boxes = [h.intervals(inf=0,sup=M,eps=s.Rational(1,8)) for h in (D,L)]
        tests = {M//2}
        if any(boxes):
            tests.update([0,M])
            for row in boxes:
                for (a,b),_ in row:
                    tests.update(range(max(0,int(s.floor(a))-1),min(M,int(s.ceiling(b))+1)+1))
        counts = []
        for z in sorted(tests):
            v,w,k = sturm(poly(coeff(z)))
            counts.append((z,v,w,k))
            if v-w != k:
                assert coeff(z)==flags(r,p,z)
                G = poly(coeff(z))
                h = [sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(coeff(z))
                         if 0 <= i-j <= r-1-2*j) for i in range(r)]
                print("CANDIDATE r,p,m,G,H (ascending),H squarefree Sturm:",
                      r,p,z,coeff(z),h,sturm(poly(h)),flush=True)
        print("p,M",p,M,"discriminant/LC boxes",boxes,"(m,V-,V0,sqfdeg)",counts,flush=True)
        if (r,p) in ((7,17),(13,31)):
            print("G at maximum m, ascending",coeff(M),flush=True)
    print("common rational separators for all six endpoints:",cuts(endpoints,d),flush=True)
print("integer triples covered:",total)
```
