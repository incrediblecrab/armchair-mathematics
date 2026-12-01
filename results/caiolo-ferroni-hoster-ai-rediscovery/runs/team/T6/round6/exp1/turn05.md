```python
from math import comb
from itertools import accumulate
from functools import cache
import sympy as sp

t = sp.Symbol("t")

def gamma(h):
    d = len(h)-1
    v = list(h)
    p = []
    for j in range(d//2+1):
        p.append(v[j])
        for k in range(d-2*j+1):
            v[j+k] -= p[-1]*comb(d-2*j,k)
    assert not any(v)
    return tuple(p)

def add(p,q,k=1):
    return tuple(a+k*b for a,b in zip(p,q))

def poly(p):
    return sp.Poly.from_list(p[::-1],t,domain=sp.ZZ)

A = [(1,),(1,)]
for r in range(2,25):
    p = A[-1]
    A.append(tuple((j+1)*(p[j] if j<len(p) else 0)
                   +(r-j)*(p[j-1] if j else 0) for j in range(r)))

def uniform(n,r):
    h = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for k in range(1,r-j):
            for i,z in enumerate(A[j]):
                h[k+i] += w*z
    return gamma(h)

def single(n,m):
    o = n-m
    def rk(a,b):
        return a+b-3+min(3,min(2,m-a)+o-b)
    rows = []
    for a in range(m+1):
        for b in range(o+1):
            r = rk(a,b)
            if (a<m and rk(a+1,b)==r) or (b<o and rk(a,b+1)==r):
                continue
            if r==0:
                rows.append((a,b,0,(1,)))
                continue
            top = (a,b)==(m,o)
            diff = [0]*(r+2-int(top))
            for c,d,s,f in rows:
                if c<=a and d<=b:
                    gap = r-s
                    w = (-1 if gap%2==0 else 1)*comb(a,c)*comb(b,d)
                    for i,z in enumerate(f):
                        diff[i] += w*z
                        diff[i+gap+1-int(top)] -= w*z
            z = tuple(accumulate(diff))
            assert z[-1]==0
            f = z[:-1]
            assert f==f[::-1]
            if top:
                return gamma(f)
            rows.append((a,b,r,f))
    raise AssertionError("no top flat")

def test(n):
    r = n-3
    g = (r-1)//2
    N = comb(n,2)
    U = uniform(n,r)
    E = gamma(A[r])
    G = poly(E)
    C = {m:add(single(n,m),U,-1) for m in range(3,n-1)}
    assert C[3]==tuple(-z for z in E)
    assert add(U,C[n-2])==uniform(n-1,r)
    # The affine correction for a formal (n-1)-line equals that for an
    # (n-2)-line and costs more. Its inclusion cannot lower any minimum.
    ways = [1]+[0]*N
    totals = []
    for m in range(3,n):
        w = comb(m,2)
        for b in range(w,N+1):
            ways[b] += ways[b-w]
        if m>=n-2:
            totals.append(sum(ways))

    unit = {m:1<<(8*(m-3)) for m in C}
    assert N//3 < 256
    def hist(code):
        return [(m,(code//u)%256) for m,u in unit.items() if (code//u)%256]
    @cache
    def corr(code):
        h = hist(code)
        return tuple(sum(k*C[m][j] for m,k in h) for j in range(g+1))

    intervals = G.intervals(eps=sp.Rational(1,2**192))
    assert len(intervals)==g and all(hi<0 and mult==1 for (lo,hi),mult in intervals)
    targets = [(g-j,iv) for j,(iv,_) in enumerate(intervals)]+[(0,None)]
    records = []
    for i,iv in targets:
        if iv is None:
            v = [0]*g+[1]
            err = [0]*(g+1)
        else:
            lo,hi = iv
            B = 1<<180
            a,b = int(sp.floor(B*lo)),int(sp.ceiling(B*hi))
            M = max(abs(a),abs(b))
            v = [(-1)**(i-1)*a**j*B**(g-j) for j in range(g+1)]
            err = [0]+[(b-a)*j*M**(j-1)*B**(g-j) for j in range(1,g+1)]
        def val(p):
            return sum(a*b for a,b in zip(p,v))
        def error(p):
            return sum(abs(a)*b for a,b in zip(p,err))
        def sign(p):
            w = val(p)
            if iv is None or not any(p) or abs(w)>error(p):
                return (w>0)-(w<0)
            P = poly(p)
            l,h = iv
            if l!=h and G.gcd(P).count_roots(l,h):
                return 0
            while l!=h and P.count_roots(l,h):
                l,h = G.refine_root(l,h,eps=(h-l)/2**32)
            return (-1)**(i-1)*int(sp.sign(P.eval((l+h)/2)))
        def ratiofloor(p):
            K = 10**9
            k = K*val(p)//val(U)
            def compare(j):
                return sign(tuple(K*x-j*y for x,y in zip(p,U)))
            while compare(k)<0:
                k-=1
            while compare(k+1)>=0:
                k+=1
            return k

        assert sign(U)>0
        items = [m for m in C if (not i or m!=3) and sign(C[m])<0]
        tol = 2*(N//3)*max((error(C[m]) for m in items),default=0)
        costs = [0]*(N+1)
        codes = [0]*(N+1)
        for m in items:
            w = comb(m,2)
            cm = val(C[m])
            for b in range(w,N+1):
                cv = costs[b-w]+cm
                cc = codes[b-w]+unit[m]
                old = codes[b]
                if old==cc:
                    continue
                delta = cv-costs[b]
                take = (delta<0 if iv is None or abs(delta)>tol
                        else sign(add(corr(cc),corr(old),-1))<0)
                if take:
                    costs[b],codes[b] = cv,cc
        code = codes[N]
        p = add(U,corr(code))
        records.append((i,ratiofloor(p),hist(code),sign(p),p[-1]))

    w = min(records[:-1],key=lambda z:z[1])
    lc = records[-1]
    print(n,"pair-only integer histogram counts (m<=n-2, m<=n-1)",totals,
          "positive separators",sum(z[3]>0 for z in records[:-1]),"/",g,
          "least separator (i,floor1e9,hist)",w[:3],
          "minimum LC (actual,floor1e9,hist)",(lc[4],lc[1],lc[2]),
          flush=True)
    corr.cache_clear()
    return totals[1]

print("total formal pair-budget histograms:",sum(test(n) for n in range(15,25)))
```
