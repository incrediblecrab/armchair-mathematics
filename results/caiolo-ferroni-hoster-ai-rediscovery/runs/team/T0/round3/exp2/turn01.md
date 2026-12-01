```python
from math import comb
from fractions import Fraction
from itertools import accumulate, product
from functools import lru_cache

C = lru_cache(None)(comb)

def expand(g, d):
    return tuple(sum(a*C(d-2*j, i-j) for j,a in enumerate(g)
                     if j <= i <= d-j) for i in range(d+1))

def gamma(H):
    d = len(H)-1
    g = []
    for i in range(d//2+1):
        g.append(H[i]-sum(a*C(d-2*j, i-j) for j,a in enumerate(g)))
    assert expand(g,d) == tuple(H)
    return tuple(g)

def single(n,s):
    b = n-s
    def rk(i,j):
        return i+j-3+min(3,min(2,s-i)+b-j)
    flats = {}
    for i in range(s+1):
        for j in range(b+1):
            q = rk(i,j)
            if (i<s and rk(i+1,j)==q) or (j<b and rk(i,j+1)==q):
                continue
            if q==0:
                flats[i,j] = (q,(1,))
                continue
            top = (i,j)==(s,b)
            diff = [0]*(q+2)
            if top:
                shifted = [0]*(q+1)
                unshifted = [0]*(q+1)
            for (a,e),(p,f) in flats.items():
                if a>i or e>j:
                    continue
                gap = q-p
                assert gap>0
                w = C(i,a)*C(j,e)*(-1)**gap
                for l,z in enumerate(f):
                    u = w*z
                    diff[l] -= u
                    diff[l+gap+1] += u
                    if top:
                        shifted[l+gap] += u
                        unshifted[l] += u
            f = tuple(accumulate(diff[:-1]))
            assert f == f[::-1]
            flats[i,j] = (q,f)
            if top:
                H = tuple(x+y for x,y in zip(f,shifted))
                assert H[-1]==0 and tuple(x+y for x,y in zip(f,unshifted))==(0,)+H[:-1]
                return gamma(H[:-1])

def eulerian(r):
    A = [(1,)]
    for k in range(1,r+1):
        p = A[-1]
        A.append(tuple((j+1)*(p[j] if j<len(p) else 0)
                       +(k-j)*(p[j-1] if j else 0) for j in range(k)))
    return A

def uniform_check(n,r,A):
    H = [C(n-1,r-1)]+[0]*(r-1)
    for j in range(r-1):
        m = C(n,j)*C(n-j-1,r-j-1)
        for k,z in enumerate(A[j]):
            for h in range(1,r-j):
                H[k+h] += m*z
    return tuple(H)

def evalscaled(g,cut):
    if cut is None:
        return g[-1]*(-1)**(len(g)-1)
    p,q = -cut.numerator,cut.denominator
    z = g[-1]
    w = 1
    for a in reversed(g[:-1]):
        w *= q
        z = z*p+a*w
    return z

def knap(items,cap):
    dp = [0]*(cap+1)
    for w,c in items:
        if c<0:
            for i in range(w,cap+1):
                u = dp[i-w]+c
                if u<dp[i]:
                    dp[i]=u
    return dp[-1]

cuts = sorted({Fraction(j)*Fraction(2)**e for e in range(-48,9)
               for j in range(1,16,2)})
def encoding(c):
    return "inf" if c is None else str(c)

def experiment(m,h,k):
    n = m+h+k
    r,d = n-3,n-4
    D = d//2
    g0 = single(n,0)
    A = eulerian(r)
    assert expand(g0,d)==uniform_check(n,r,A)
    sizes = range(3,n)
    delta = {s:tuple(y-x for x,y in zip(g0,single(n,s))) for s in sizes}
    assert expand(delta[3],d)==tuple(-a for a in A[r])
    grid = {}
    for flags in product(range(2),repeat=3):
        base = tuple(x+sum(f*delta[s][j] for f,s in zip(flags,(m,h,k)))
                     for j,x in enumerate(g0))
        for v in range(h*k+1):
            grid[flags,v] = tuple(x+v*y for x,y in zip(base,delta[3]))
    assert all(min(g)>0 for g in grid.values())
    if n==13:
        print("sample H*, all groups, full triples:",expand(grid[(1,1,1),h*k],d))
        print("sample gamma:",grid[(1,1,1),h*k])

    bins = [[] for _ in range(D+1)]
    j = 0
    for c in cuts:
        z = evalscaled(g0,c)
        if not z:
            continue
        if z*(-1)**j<0:
            j += 1
        bins[j].append(c)
    assert j==D
    bins[0] = [Fraction(0)]
    bins[D] = [None]
    for j in range(1,D):
        idx = {c:i for i,c in enumerate(bins[j])}
        mid = (len(idx)-1)/2
        bins[j].sort(key=lambda c:(int(c.numerator & (c.numerator-1)!=0),
                                    abs(idx[c]-mid),c.denominator))
    def grid_bound(j,c):
        return min((-1)**j*evalscaled(g,c) for g in set(grid.values()))
    gcuts = [next((encoding(c) for c in row if grid_bound(j,c)>0),False)
             for j,row in enumerate(bins)]
    print("grid",n,(m,h,k),"count",len(grid),"distinct",len(set(grid.values())),
          "cuts",gcuts,flush=True)
    if False in gcuts:
        import sympy as sp
        t = sp.Symbol("t")
        for key,g in grid.items():
            P = sp.Poly.from_list(list(reversed(g)),gens=t).sqf_part()
            cnt = P.count_roots(-sp.oo,0)
            if cnt != P.degree():
                H = expand(g,d)
                Q = sp.Poly.from_list(list(reversed(H)),gens=t).sqf_part()
                print("FAIL",m,h,k,key,"H",H,"sqf degree / nonpositive roots",
                      Q.degree(),Q.count_roots(-sp.oo,0),flush=True)
                return
        print("individual exact counts pass")

    budget = C(n,2)
    @lru_cache(None)
    def values(j,c):
        sign = (-1)**j
        return sign*evalscaled(g0,c), {s:sign*evalscaled(delta[s],c) for s in sizes}

    def pairbound(j,c):
        z,v = values(j,c)
        return z+knap([(C(s,2),v[s]) for s in sizes],budget)

    def stratbound(j,c):
        z,v = values(j,c)
        best = z
        for L in sizes:
            other = range(3,min(L,n-L+1)+1)
            b1 = knap([(C(s,2),v[s]) for s in other],budget-C(L,2))
            b2 = knap([(C(s-1,2),v[s]) for s in other],C(n-L,2))
            best = min(best,z+v[L]+max(b1,b2))
        return best

    cert = []
    for j,row in enumerate(bins):
        for tag,fn in [('P',pairbound),('L',stratbound)]:
            for c in row:
                b = fn(j,c)
                if b>0:
                    cert.append((tag,encoding(c),b))
                    break
            else:
                continue
            break
        else:
            cert.append(('?',j,0))
    print("broad",n,[(tag,c) for tag,c,b in cert],
          "min scaled integer bound",min(b for tag,c,b in cert),flush=True)

for m in (6,10,14):
    for h,k in ((3,4),(5,5)):
        experiment(m,h,k)
```
