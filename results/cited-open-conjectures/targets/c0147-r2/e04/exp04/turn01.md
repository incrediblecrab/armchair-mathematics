```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, zip_longest
from math import comb, factorial, prod
from fractions import Fraction
import sympy as S

def parts(n, cap):
    if not n:
        yield ()
    for r in range(min(n, cap), 0, -1):
        for v in parts(n-r, r):
            yield (r,) + v

def below(v, mu):
    return all(a <= b for a,b in zip(accumulate(x for x,y in zip_longest(v,mu,fillvalue=0)),
                                      accumulate(y for x,y in zip_longest(v,mu,fillvalue=0))))

@cache
def chi(v, rho):
    if not rho:
        return int(not v)
    l = len(v)
    beta = [x+l-1-i for i,x in enumerate(v)]
    ans = 0
    for i,b in enumerate(beta):
        h = b-rho[0]
        if h < 0 or h in beta:
            continue
        z = sorted(beta[:i]+[h]+beta[i+1:], reverse=True)
        nu = tuple(y for j,x in enumerate(z) if (y := x-l+1+j) > 0)
        ans += (-1)**sum(h < x < b for x in beta)*chi(nu,rho[1:])
    return ans

@cache
def pieri(v, cols):
    if not cols:
        return int(not v)
    ans = 0
    for rows in combinations(range(len(v)), cols[-1]):
        nu = [x-(i in rows) for i,x in enumerate(v)]
        if all(x >= y for x,y in zip(nu, nu[1:])):
            ans += pieri(tuple(x for x in nu if x), cols[:-1])
    return ans

def factors(exps):
    p = [1]
    for e in exps:
        p = [x-y for x,y in zip(p+[0]*e, [0]*e+p)]
    return p

def recover(mu):
    n = sum(mu)
    cells = [(r-j, 1+sum(s >= j for s in mu[i+1:]))
             for i,r in enumerate(mu) for j in range(1,r+1)]
    A,L = map(sum,zip(*cells))
    K = A+1
    H = A+K*L
    diag = factors(a+K*w for a,w in cells)
    pp = list(parts(n,n))
    sub = [v for v in pp if below(v,mu)]
    top = sub.index(mu)
    f = factorial(n)
    scale = [f//prod(r**m*factorial(m) for r,m in Counter(rho).items()) for rho in pp]
    X = [[chi(v,rho) for rho in pp] for v in sub]
    dual = [[(r,x*scale[r]) for r,x in enumerate(row) if x] for row in X]
    trans = [[(j,x) for j,x in enumerate(col) if x] for col in zip(*X)]
    assert all(sum(a*X[j][r] for r,a in row) == f*(i==j)
               for i,row in enumerate(dual) for j in range(len(sub)))

    # R_rho = num/den from (2.1). W=(R_rho-1)V, V=sum_lambda chi_lambda N_lambda.
    prec = H//2+1
    V = [[0]*prec for _ in pp]
    W = [[0]*prec for _ in pp]
    filters = []
    for rho in pp:
        num = factors(rho)
        den = factors(K*r for r in rho)
        diff = [x-y for x,y in zip_longest(num,den,fillvalue=0)]
        filters.append(([(i,x) for i,x in enumerate(diff) if x and i<prec],
                        [(i,-x) for i,x in enumerate(den) if i and x and i<prec]))
    cols = [[] for _ in sub]
    for d in range(prec):
        wd = []
        for v,w,(u,z) in zip(V,W,filters):
            w[d] = sum(x*v[d-i] for i,x in u if i<=d) + sum(x*w[d-i] for i,x in z if i<=d)
            wd.append(w[d])
        nd = []
        for j,row in enumerate(dual):
            if j == top:
                val = diag[d]
            else:
                val,rem = divmod(-sum(x*wd[r] for r,x in row),f)
                assert rem == 0
            cols[j].append(val)
            nd.append(val)
        for v,row in zip(V,trans):
            v[d] = sum(x*nd[j] for j,x in row)
    sign = (-1)**n
    polys = [p+[sign*p[H-d] for d in range(prec,H+1)] for p in cols]
    assert polys[top] == diag

    # Full Gram residuals, not just the series prefix. Clear denominators by
    # C=prod_{j=1}^n(1-q^(Kj)). In each successive block of r indices pick
    # one multiple of r, cancelling that denominator by a geometric sum.
    # A base exceeding the coefficient l1 bound makes a zero evaluation exact.
    norm = sum(sum(map(abs,p)) for p in polys)
    bits = (len(pp)*f**3*(4*n)**n*norm+1).bit_length()
    def pack(p):
        z = 0
        for x in reversed(p):
            z = (z << bits)+x
        return z
    packed = list(map(pack,polys))
    residual_terms = []
    for rho,row in zip(pp,trans):
        z = sum(x*packed[j] for j,x in row)
        used = set()
        offset = 0
        for r in rho:
            j = (offset//r+1)*r
            assert offset < j <= offset+r
            used.add(j)
            z = sum(z << (bits*K*r*i) for i in range(j//r))
            z -= z << (bits*r)
            offset += r
        for j in range(1,n+1):
            if j not in used:
                z -= z << (bits*K*j)
        residual_terms.append(z)
    assert all(sum(x*residual_terms[r] for r,x in row)==0
               for j,row in enumerate(dual) if j!=top)
    print("GRAM",mu,"n,A,L,slope,H", (n,A,L,K,H),"allowed",len(sub),
          "full zero residuals",len(sub)-1,"packing bits",bits,flush=True)
    return cells, {v:[p[h*K:(h+1)*K] for h in range(L+1)] for v,p in zip(sub,polys)}

def differences(a):
    while a:
        yield a[0]
        a = [y-x for x,y in zip(a,a[1:])]

def experiment(mu, target=None):
    cells, data = recover(mu)
    n = len(cells)
    A,L = map(sum,zip(*cells))
    weights = [w for a,w in cells]
    shape_cols = tuple(sum(r>=j for r in mu) for j in range(1,mu[0]+1))
    base = factors(weights)
    if target is not None:
        data = {target:data[target]}
    worst = None
    small = [0,0,0,0]   # polynomials, identically zero, positive entries, negative entries
    checks = Counter()
    failures = []
    first_negative = None
    for lam,b in data.items():
        c = pieri(lam,shape_cols)
        assert c>0 and [sum(row) for row in b] == [c*x for x in base]
        assert all(b[h][i] == (-1)**n*b[L-h][A-i] for h in range(L+1) for i in range(A+1))
        M = sum(abs(x) for row in b for x in accumulate(row[:0:-1]))
        rat = Fraction(M,c)
        if worst is None or rat>worst[0]:
            worst = (rat,lam,M,c)
        for u in range(n):
            moments = [sum(comb(i,u)*x for i,x in enumerate(row)) for row in b]
            for v in range(n-u):
                assert sum(comb(h,v)*x for h,x in enumerate(moments))==0
                checks["Taylor zeros"] += 1

        # On d>=A every edge binomial, shifted by A, has positive
        # constant and nonnegative ordinary coefficients.
        if min(b[0])>=0:
            checks["edges positive on [A,infinity)"] += 1
        else:
            x = S.Symbol("x")
            edge = S.Poly(sum(z*prod(x+A-i+j for j in range(1,n))
                              for i,z in enumerate(b[0])),x)
            roots = edge.intervals(inf=0)
            print("EDGE",mu,lam,"roots after shift by A",roots,flush=True)
        for d in range(A):
            val = sum(b[0][i]*comb(d-i+n-1,n-1) for i in range(d+1))
            checks["small edge negatives"] += val<0
            if val<0 and first_negative is None:
                first_negative = (mu,lam,d+1,d,val)

        entries = [(i,h,x) for h,row in enumerate(b) for i,x in enumerate(row) if x]
        samples = {}
        for k in range(1,A+n+2):
            D = A+k*L-n
            p = [0]*(D+n+1)
            for i,h,x in entries:
                p[i+k*h] += x
            for _ in range(n):
                p = list(accumulate(p))
            assert not any(p[D+1:])
            p = p[:D+1]
            assert p==p[::-1]
            samples[k] = p
            if k<=A:
                small[0]+=1
                small[1]+=not any(p)
                small[2]+=sum(x>0 for x in p)
                small[3]+=sum(x<0 for x in p)
            if min(p)<0 and first_negative is None:
                d = next(d for d,x in enumerate(p) if x<0)
                val = sum(x*comb(d-i-k*h+n-1,n-1) for i,h,x in entries if i+k*h<=d)
                assert val==p[d]
                first_negative = (mu,lam,k,d,val)

        for j in range(L//2+1):
            for r in range(A+1):
                seq = [samples[k][j*k+r] for k in range(A+1,A+n+1)]
                for order,v in enumerate(differences(seq)):
                    checks["band differences"]+=1
                    if v<0:
                        checks["bad band differences"]+=1
                        if len(failures)<5: failures.append((lam,"band",j,r,order,v))
            grid = []
            for a in range(n):
                r = A+1+a
                grid.append([samples[k][j*k+r] for k in range(r+1,r+1+n-a)])
            for u in range(n):
                for v,z in enumerate(differences(grid[0])):
                    checks["gap differences"]+=1
                    if z<0:
                        checks["bad gap differences"]+=1
                        if len(failures)<5: failures.append((lam,"gap",j,u,v,z))
                grid = [[y-x for x,y in zip(p,q)] for p,q in zip(grid,grid[1:])]
    # One worst M/c covers every tested target of this shape.
    rat,lam,M,c = worst
    x = S.Symbol("x")
    Q = S.Poly(c*prod(x+j for j in range(n-1)) -
               (n-1)*M*prod(L*x+A-2-j for j in range(n-2)),x)
    lo,hi = 0,1
    assert Q.eval(lo)<0
    while Q.eval(hi)<=0:
        lo,hi = hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if Q.eval(mid)<=0: lo=mid
        else: hi=mid
    def changes(p):
        signs = [int(S.sign(a)) for a in p.all_coeffs() if a]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    v0,v1 = changes(Q.shift(lo)),changes(Q.shift(hi))
    assert Q.eval(hi)>0 and v1==0 and (Q.eval(lo)==0 or v0==1)
    assert (L-2)*hi >= A+n-2
    print("CUTOFF",mu,"worst target,M,c,ratio",lam,M,c,str(rat),
          "largest root bracket",(lo,hi),"endpoint signs",
          (int(S.sign(Q.eval(lo))),int(S.sign(Q.eval(hi)))),"shift variations",(v0,v1))
    print("SEARCH",mu,"tested targets",len(data),"small",small,"checks",dict(checks),
          "first failed differences",failures,"actual negative",first_negative,flush=True)

experiment((4,3,2,1))
experiment((4,4,3,2))
experiment((4,4,3,2,1),(3,3,2,2,1,1,1,1))
```
