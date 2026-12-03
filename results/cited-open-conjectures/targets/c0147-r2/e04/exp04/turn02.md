```python
from collections import Counter
from functools import cache
from itertools import accumulate, zip_longest
from math import comb, factorial, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for r in range(min(n, cap), 0, -1):
        for s in partitions(n-r, r):
            yield (r,)+s

@cache
def character(v, rho):
    if not rho:
        return int(not v)
    l = len(v)
    beta = [a+l-i-1 for i,a in enumerate(v)]
    result = 0
    for i,b in enumerate(beta):
        t = b-rho[0]
        if t < 0 or t in beta:
            continue
        z = sorted(beta[:i]+[t]+beta[i+1:], reverse=True)
        nu = tuple(a for j,bj in enumerate(z) if (a := bj-l+j+1)>0)
        result += (-1)**sum(t<a<b for a in beta)*character(nu,rho[1:])
    return result

def factors(exps):
    p = [1]
    for e in exps:
        p = [x-y for x,y in zip(p+[0]*e,[0]*e+p)]
    return p

def certified_layers(mu):
    n = sum(mu)
    cells = [(r-j,1+sum(s>=j for s in mu[i+1:]))
             for i,r in enumerate(mu) for j in range(1,r+1)]
    A,L = map(sum,zip(*cells))
    K = A+1
    H = A+K*L
    diag = factors(a+K*w for a,w in cells)
    pp = list(partitions(n,n))
    sub = [v for v in pp if all(x<=0 for x in accumulate(
        a-b for a,b in zip_longest(v,mu,fillvalue=0)))]
    assert sub[0]==mu
    f = factorial(n)
    mult = [f//prod(r**m*factorial(m) for r,m in Counter(rho).items()) for rho in pp]
    X = [[character(v,rho) for rho in pp] for v in sub]
    dual = [[(i,a*mult[i]) for i,a in enumerate(row) if a] for row in X]
    trans = [[(j,a) for j,a in enumerate(col) if a] for col in zip(*X)]
    assert all(sum(x*X[j][i] for i,x in row)==f*(l==j)
               for l,row in enumerate(dual) for j in range(len(sub)))
    prec = H//2+1
    V,W = ([[0]*prec for rho in pp] for _ in range(2))
    filters = []
    for rho in pp:
        u,z = factors(rho),factors(K*r for r in rho)
        diff = [x-y for x,y in zip_longest(u,z,fillvalue=0)]
        filters.append(([(i,x) for i,x in enumerate(diff[:prec]) if x],
                        [(i,-x) for i,x in enumerate(z[:prec]) if i and x]))
    P = [[] for _ in sub]
    for d in range(prec):
        wd = []
        for v,w,(u,z) in zip(V,W,filters):
            w[d] = sum(x*v[d-i] for i,x in u if i<=d)+sum(x*w[d-i] for i,x in z if i<=d)
            wd.append(w[d])
        nd = [diag[d]]
        for row in dual[1:]:
            a,b = divmod(-sum(x*wd[i] for i,x in row),f)
            assert not b
            nd.append(a)
        for p,a in zip(P,nd):
            p.append(a)
        for v,row in zip(V,trans):
            v[d] = sum(x*nd[j] for j,x in row)
    sign = (-1)**n
    P = [p+[sign*p[H-d] for d in range(prec,H+1)] for p in P]
    assert P[0]==diag
    norm = sum(sum(map(abs,p)) for p in P)
    bits = (len(pp)*f**3*(4*n)**n*norm+1).bit_length()
    def pack(p):
        a = 0
        for b in reversed(p):
            a = (a<<bits)+b
        return a
    packed = list(map(pack,P))
    terms = []
    for rho,row in zip(pp,trans):
        a = sum(x*packed[j] for j,x in row)
        used,offset = set(),0
        for r in rho:
            j = (offset//r+1)*r
            assert offset<j<=offset+r
            used.add(j)
            a = sum(a<<(bits*K*r*i) for i in range(j//r))
            a -= a<<(bits*r)
            offset += r
        for j in range(1,n+1):
            if j not in used:
                a -= a<<(bits*K*j)
        terms.append(a)
    assert all(sum(x*terms[i] for i,x in row)==0 for row in dual[1:])
    print("full Gram certificate",mu,K,len(dual)-1,flush=True)
    return cells,{v:[p[h*K:(h+1)*K] for h in range(L+1)] for v,p in zip(sub,P)}

def refined_fallback(mu):
    # Test the q=1-product fallback without using any forward differences of F.
    cells,data = certified_layers(mu)
    n = len(cells)
    A,L = map(sum,zip(*cells))
    p = n-1
    fac = factorial(p)
    base = factors(w for a,w in cells)
    J = L//2
    # T[i][m]=[y^m] prod_{s=1}^p(y+s-i).
    T = []
    for i in range(A+1):
        t = [1]
        for s in range(1,p+1):
            t = [u+(s-i)*v for u,v in zip([0]+t,t+[0])]
        T.append(t)
    # fac times the ell-th degree-p Bernstein coefficient of (b+x)^m.
    W = [[[sum(comb(m,t)*b**(m-t)*comb(ell,t)*(fac//comb(p,t))
               for t in range(min(m,ell)+1))
           for m in range(p+1)] for b in range(J+1)] for ell in range(p+1)]
    def bern(rows,j,ell):
        return [sum(W[ell][j-h][m]*rows[h][m] for h in range(j+1))
                for m in range(p+1)]
    br = [[x*y for y in T[0]] for x in base]
    reference = {(j,l):bern(br,j,l) for j in range(1,J+1) for l in range(p+1)}
    assert all(u[-1]>0 for u in reference.values())
    corrections = [[prod(r+s-i for s in range(1,p+1)) if i>r else 0
                    for i in range(A+1)] for r in range(A)]
    def cutoff(B,penalty):
        # B*k^p > sum_m penalty[m]*k^m is monotone after division by k^p.
        def good(k):
            a = B
            for b in reversed(penalty):
                a = a*k-b
            return a>0
        if good(A+1):
            return A+1
        lo,hi = A+1,2*(A+1)
        while not good(hi):
            lo,hi=hi,2*hi
        while hi-lo>1:
            mid=(hi+lo)//2
            if good(mid): hi=mid
            else: lo=mid
        assert not good(lo) and good(hi)
        return hi
    worst = (0,)
    counts = Counter()
    histogram = []
    target_cutoff = None
    for lam,b in data.items():
        c = sum(b[0])
        assert c>0 and [sum(row) for row in b]==[c*x for x in base]
        assert min(b[0])>=0
        assert all(b[h][i]==(-1)**n*b[L-h][A-i] for h in range(L+1) for i in range(A+1))
        for u in range(n):
            col = [sum(comb(i,u)*x for i,x in enumerate(row)) for row in b]
            for v in range(n-u):
                assert sum(comb(h,v)*x for h,x in enumerate(col))==0
        rows = [[sum(x*T[i][m] for i,x in enumerate(row)) for m in range(p+1)] for row in b]
        K = A+1
        for j in range(1,J+1):
            R = fac*max(abs(sum(x*y for x,y in zip(b[j],z))) for z in corrections)
            for ell in range(p+1):
                f = bern(rows,j,ell)
                v = [c*x for x in reference[j,ell]]
                assert f[p]==v[p]>0
                penalty = [max(0,-y)+abs(x-y) for x,y in zip(f[:p],v[:p])]
                penalty[0] += R
                k = cutoff(v[p],penalty)
                counts["Bernstein inequalities"] += 1
                if k>K:
                    K = k
                if k>worst[0]:
                    worst = (k,lam,j,ell)
        histogram.append(K)
        if lam==(3,3,2,2,1,1,1,1):
            target_cutoff=K
        entries = [(i,h,x) for h,row in enumerate(b) for i,x in enumerate(row) if x]
        # All k>=K are already covered by the comparison to the q=1 product;
        # small exponents d<k are covered by b[0]>=0. Check remaining k directly.
        if K>450:
            counts["targets over enumeration budget"] += 1
        for k in range(1,min(K,451)):
            D = A+k*L-n
            dmax = D//2
            q = [0]*(dmax+1)
            for i,h,x in entries:
                d=i+k*h
                if d<=dmax: q[d]+=x
            for _ in range(n):
                q = list(accumulate(q))
            counts["direct polynomials"] += 1
            counts["direct half-coefficients"] += len(q)
            counts["zero polynomials"] += not any(q)
            if min(q)<0:
                d = next(d for d,x in enumerate(q) if x<0)
                val = sum(x*comb(d-i-k*h+p,p) for i,h,x in entries if i+k*h<=d)
                assert val==q[d]
                print("COUNTEREXAMPLE",mu,lam,k,d,val,flush=True)
                return
    print("FALLBACK",mu,"targets",len(data),"worst (K,lambda,j,ell)",worst,
          "range of per-target K",(min(histogram),max(histogram)),
          "designated target K",target_cutoff,dict(counts),flush=True)

for mu in [(4,3,2,1),(4,4,3,2),(4,4,3,2,1)]:
    refined_fallback(mu)
```
