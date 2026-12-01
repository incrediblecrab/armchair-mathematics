```python
from math import comb
from functools import cache
from itertools import accumulate
import sympy as sp

t = sp.Symbol("t")
def poly(p):
    return sp.Poly.from_list(list(reversed(p)), t, domain=sp.ZZ)

def lin(a, p, b, q):
    return tuple(a*x + b*y for x, y in zip(p, q))

def gamma(h):
    d = len(h)-1
    v = list(h)
    out = []
    for j in range(d//2+1):
        a = v[j]
        out.append(a)
        for k in range(d-2*j+1):
            v[j+k] -= a*comb(d-2*j, k)
    assert not any(v)
    return tuple(out)

A = [[1], [1]]
for k in range(2, 25):
    p = A[-1]
    A.append([(j+1)*(p[j] if j < len(p) else 0)
              + (k-j)*(p[j-1] if j else 0) for j in range(k)])

def uniform(r, n):
    h = [comb(n-1, r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n, j)*comb(n-j-1, r-j-1)
        for i, a in enumerate(A[j]):
            for k in range(1, r-j):
                h[i+k] += w*a
    return gamma(h)

def single(n, m):
    o = n-m
    def rank(a, b):
        return a+b-3 + min(3, min(2, m-a) + o-b)
    rows = []
    for a in range(m+1):
        for b in range(o+1):
            r = rank(a, b)
            if (a<m and rank(a+1,b)==r) or (b<o and rank(a,b+1)==r):
                continue
            if r == 0:
                rows.append((a,b,r,[1]))
                continue
            top = (a,b) == (m,o)
            diff = [0]*(r+2)
            for c,d,s,f in rows:
                if c>a or d>b:
                    continue
                gap = r-s
                w = (-1 if gap%2==0 else 1)*comb(a,c)*comb(b,d)
                # Prop. 4.6 for F; combining 4.6 and 4.7 shortens
                # the geometric sum by one at the top to give H.
                end = gap+1-int(top)
                for i, z in enumerate(f):
                    v = w*z
                    diff[i] += v
                    diff[i+end] -= v
            f = list(accumulate(diff))[:r+1-int(top)]
            assert f == f[::-1]
            if top:
                return gamma(f)
            rows.append((a,b,r,f))
    raise AssertionError("missing top")

class Evaluation:
    def __init__(self, g, G=None, interval=None, s=1):
        self.G = G
        self.interval = interval
        if G is None:
            self.val = [0]*g+[1]
            self.err = [0]*(g+1)
        else:
            lo,hi = interval
            B = 1 << 180
            a,b = int(sp.floor(B*lo)),int(sp.ceiling(B*hi))
            M = max(abs(a),abs(b))
            self.val = [s*a**j*B**(g-j) for j in range(g+1)]
            self.err = [0]+[(b-a)*j*M**(j-1)*B**(g-j) for j in range(1,g+1)]
        self.s = s

    def v(self, p):
        return sum(a*b for a,b in zip(p,self.val))

    def error(self, p):
        return sum(abs(a)*b for a,b in zip(p,self.err))

    def sign(self, p):
        v = self.v(p)
        if self.G is None or not any(p):
            return (v>0)-(v<0)
        if abs(v)>self.error(p):
            return (v>0)-(v<0)
        P = poly(p)
        lo,hi = self.interval
        if lo!=hi and self.G.gcd(P).count_roots(lo,hi):
            return 0
        while lo!=hi and P.count_roots(lo,hi):
            lo,hi = self.G.refine_root(lo,hi,eps=(hi-lo)/2**32)
        return self.s*int(sp.sign(P.eval((lo+hi)/2)))

    def ratiofloor(self, p, u, den=1):
        scale = 10**9
        k = scale*self.v(p)//(den*self.v(u))
        while self.sign(lin(scale,p,-k*den,u)) < 0:
            k -= 1
        while self.sign(lin(scale,p,-(k+1)*den,u)) >= 0:
            k += 1
        return k

def test(n):
    r = n-3
    g = (r-1)//2
    E = gamma(A[r])
    G = poly(E)
    U = uniform(r,n)
    pencil = uniform(r,n-1)
    assert single(n,2)==U and single(n,n-1)==pencil
    C = {m:lin(1,single(n,m),-1,U) for m in range(3,n-1)}
    assert C[3]==tuple(-x for x in E)
    N = comb(n,2)
    pairs = {m:comb(m,2) for m in C}
    outside = {m:comb(m-1,2) for m in C}
    zero = (0,)*(g+1)
    intervals = G.intervals(eps=sp.Rational(1,2**182))
    assert len(intervals)==g and all(b<0 and mult==1 for (a,b),mult in intervals)
    targets = [(g-j,Evaluation(g,G,iv,(-1)**(g-j-1)))
               for j,(iv,_) in enumerate(intervals)]
    targets.append(("lc",Evaluation(g)))
    unit = {m:1 << (7*(m-3)) for m in C}
    assert N//3 < 128
    def counts(code):
        return [(m,(code//unit[m])%128) for m in C if (code//unit[m])%128]
    @cache
    def correction(code):
        p = zero
        for m,k in counts(code):
            p = lin(1,p,k,C[m])
        return p

    records = []
    fails = []
    for label,q in targets:
        assert q.sign(U)>0
        sizes = [m for m in C if label=="lc" or m!=3]
        losses = [m for m in sizes if q.sign(C[m])<0]
        worst, den = zero, 1
        for m in losses:
            if q.sign(lin(den,C[m],-pairs[m],worst))<0:
                worst,den = C[m],pairs[m]
        pairpoly = lin(den,U,N,worst)
        pf = q.ratiofloor(pairpoly,U,den)
        raw = {m:q.v(C[m]) for m in C}
        tol = 2*(N//3+1)*max((q.error(C[m]) for m in losses),default=0)

        def less(v,code,w,old):
            if code==old:
                return False
            if abs(v-w)>tol or not tol:
                return v<w
            return q.sign(lin(1,correction(code),-1,correction(old)))<0

        bestp,bestcode = U,0
        for L in C:
            p0,b0 = N-pairs[L],comb(n-L,2)
            items = [m for m in losses if m<=L and pairs[m]<=p0 and outside[m]<=b0]
            @cache
            def dp(j,p,b):
                if j<0:
                    return 0,0
                m = items[j]
                a,h = pairs[m],outside[m]
                lim = min(p//a,b//h)
                if j==0:
                    return lim*raw[m],lim*unit[m]
                w,old = dp(j-1,p,b)
                for k in range(1,lim+1):
                    v,code = dp(j-1,p-k*a,b-k*h)
                    v += k*raw[m]
                    code += k*unit[m]
                    if less(v,code,w,old):
                        w,old = v,code
                return w,old
            _,code = dp(len(items)-1,p0,b0)
            dp.cache_clear()
            code += unit[L]
            p = lin(1,U,1,correction(code))
            if q.sign(lin(1,p,-1,bestp))<0:
                bestp,bestcode = p,code
        bf = q.ratiofloor(bestp,U)
        nf = q.ratiofloor(pencil,U)
        assert q.sign(lin(den,bestp,-1,pairpoly))>=0
        if q.sign(bestp)<=0 or q.sign(pencil)<=0:
            fails.append((label,counts(bestcode),bestp,pencil))
        records.append((label,pf,bf,nf,counts(bestcode),bestp[-1]))

    seps,lc = records[:-1],records[-1]
    w = min(seps,key=lambda z:z[2])
    near = min(seps,key=lambda z:z[3])
    print("n",n,"pairPassSep",sum(z[1]>0 for z in seps),"/",g,
          "worstPairFloor",min(z[1] for z in seps),
          "conditionedWorst(i,floor,hist)",(w[0],w[2],w[4]),
          "pencilWorst(i,floor)",(near[0],near[3]),
          "LC(pairFloor,conditionedFloor,absoluteMin,hist,pencilLC)",
          (lc[1],lc[2],lc[5],lc[4],pencil[-1]),"failures",fails,flush=True)
    if n==18:
        p = U
        for m,k in [(3,3),(4,9),(5,9)]:
            p = lin(1,p,k,C[m])
        P = poly(p)
        print("PG(2,4) minus triangle, Gamma ascending:",p,
              "negativeSturm",P.count_roots(-sp.oo,0),
              "squarefreeDegree",P.sqf_part().degree(),flush=True)
    correction.cache_clear()

for n in range(15,25):
    test(n)
```
