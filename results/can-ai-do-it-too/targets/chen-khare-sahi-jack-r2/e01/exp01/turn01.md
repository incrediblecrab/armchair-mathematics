```python
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
from collections import Counter, defaultdict
from math import factorial, prod, gcd, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

@cache
def parts(d, cap):
    if not d:
        return ((),)
    return tuple((j,) + r for j in range(min(d, cap), 0, -1)
                 for r in parts(d-j, j))

@cache
def chi(a, r):
    if not r:
        return int(not a)
    m, k = len(a), r[0]
    beads = tuple(x + m-1-i for i, x in enumerate(a))
    ans = 0
    for b in beads:
        c = b-k
        if c < 0 or c in beads:
            continue
        moved = sorted((set(beads)-{b}) | {c}, reverse=True)
        nu = tuple(v for i, x in enumerate(moved) if (v := x-m+1+i))
        ans += (-1)**sum(c < x < b for x in beads) * chi(nu, r[1:])
    return ans

@cache
def z(r):
    return prod(k**v * factorial(v) for k,v in Counter(r).items())

def dominates(a,b):
    return all(sum(a[:k]) >= sum(b[:k]) for k in range(1,len(b)+1))

@cache
def covers(d):
    p = parts(d,d)
    return tuple((i,j) for i,a in enumerate(p) for j,b in enumerate(p)
                 if i<j and dominates(a,b) and not any(
                     dominates(a,c) and dominates(c,b) for c in p[i+1:j]))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def primitive(v):
    v = tuple(map(Q,v))
    den = lcm(*(x.denominator for x in v))
    a = tuple(int(x*den) for x in v)
    g = gcd(*a) or 1
    return tuple(x//g for x in a)

def scaled(v):
    m = max(map(abs,v)) or 1
    return np.array([float(Q(x)/m) for x in v])

def tangent_certificate(rays, w, base):
    # Prove w lies in cone(rays) + R*base, using exact coefficients.
    cols = list(rays) + [tuple(-x for x in base)]
    if not any(w):
        return []
    A = np.array([scaled(c) for c in cols]).T
    lp = linprog(np.ones(len(cols)), A_eq=A, b_eq=scaled(w),
                 bounds=(0,None), method="highs-ds")
    if not lp.success:
        return None
    for eps in (1e-10, 0):
        ids = np.flatnonzero(lp.x > eps).tolist()
        M = sp.Matrix([cols[k] for k in ids]).T
        try:
            sol, params = M.gauss_jordan_solve(sp.Matrix(w))
        except ValueError:
            continue
        sol = sol.subs({v:0 for v in params})
        if all(x >= 0 for x in sol) and M*sol == sp.Matrix(w):
            return [(k,Q(x)) for k,x in zip(ids,sol) if x]
    return None

def separator(rays, w, base):
    m = len(w)
    A = np.array([scaled(c) for c in rays])
    E = np.array([scaled(base), scaled(w)])
    lp = linprog(np.ones(2*m), A_ub=np.hstack((-A,A)), b_ub=np.zeros(len(A)),
                 A_eq=np.hstack((E,-E)), b_eq=[0,-1], method="highs-ds")
    if not lp.success:
        return None
    y = lp.x[:m]-lp.x[m:]
    def valid(v):
        return dot(base,v)==0 and dot(w,v)<0 and all(dot(c,v)>=0 for c in rays)
    for den in (100, 10000, 10**6, 10**9):
        v = tuple(Q(float(a)).limit_denominator(den) for a in y)
        if valid(v):
            return primitive(v)
    # Reconstruct the vertex from its near-tight rows rather than rounding it.
    tight = [(abs(float(a @ y)),c,0) for a,c in zip(A,rays)]
    tight += [(abs(y[j]),tuple(int(j==i) for i in range(m)),0) for j in range(m)]
    rows, rhs = [base,w], [0,-max(map(abs,w))]
    for _,c,b in sorted(tight, key=lambda x:x[0]):
        if len(rows)==m:
            break
        if sp.Matrix(rows+[c]).rank() > len(rows):
            rows.append(c)
            rhs.append(b)
    if len(rows)==m:
        v = tuple(map(Q,sp.Matrix(rows).inv()*sp.Matrix(rhs)))
        if valid(v):
            return primitive(v)
    return None

def run(d):
    n = d
    p = parts(d,d)
    N = len(p)
    X = sp.Matrix([[chi(a,r) for r in p] for a in p])
    Z = sp.diag(*(sp.Rational(1,z(r)) for r in p))
    assert X*Z*X.T == sp.eye(N)
    gens, dims = [], {}
    for q in range(1,d+1):
        ps = parts(q,q)
        polys = []
        for a in ps:
            s = {r:Q(chi(a,r),z(r)) for r in ps if chi(a,r)}
            dim = sum(x*n**len(r) for r,x in s.items())
            assert dim.denominator==1 and dim>0
            dims[a] = int(dim)
            polys.append({r:x/dim for r,x in s.items()})
        for i,a in enumerate(ps):
            gens.append((q,a,None,polys[i]))
        for i,j in covers(q):
            f = {r:polys[i].get(r,0)-polys[j].get(r,0) for r in ps}
            gens.append((q,ps[i],ps[j],{r:x for r,x in f.items() if x}))

    products = []
    def walk(start,left,f,ids,has_diff):
        if not left:
            if has_diff:
                u = tuple(dims[a]*sum(x*chi(a,r) for r,x in f.items()) for a in p)
                assert sum(u)==0
                products.append((ids,u,tuple(accumulate(u))[:-1]))
            return
        for g in range(start,len(gens)):
            q,a,b,h = gens[g]
            if q>left:
                break
            if left==q and not has_diff and b is None:
                continue
            out = defaultdict(Q)
            for r,x in f.items():
                for s,y in h.items():
                    out[tuple(sorted(r+s,reverse=True))] += x*y
            walk(g,left-q,{r:x for r,x in out.items() if x},ids+(g,),has_diff or b is not None)
    walk(0,d,{():Q(1)},(),False)
    rays = list(dict.fromkeys(primitive(c) for _,_,c in products if any(c)))
    singles = [primitive(c) for ids,_,c in products if len(ids)==1]
    deriv = []
    for i,a in enumerate(p):
        v = [Q(0)]*N
        for j in range(i+1,N):
            b = p[j]
            h = sum(Q(len(r)*chi(a,r)*chi(b,r),z(r)) for r in p)
            assert not h or dominates(a,b)
            v[j] = h*Q(dims[b],dims[a])
        v[i] = -sum(v)
        deriv.append(v)

    counts = Counter()
    print("DEGREE",d,"covers",len(covers(d)),"products",len(products),
          "distinct nonzero rays",len(rays),flush=True)
    for i,j in covers(d):
        base = tuple(int(i<=k<j) for k in range(N-1))
        du = tuple(x-y for x,y in zip(deriv[i],deriv[j]))
        w = tuple(accumulate(du))[:-1]
        cert = tangent_certificate(singles,w,base)
        if cert is not None:
            counts["cover tangent"] += 1
            if i==0:
                print("one-row: exact cover tangent",flush=True)
            continue
        cert = tangent_certificate(rays,w,base)
        if cert is not None:
            counts["product tangent"] += 1
            if i==0:
                print("one-row: exact full tangent; witness uses",len(cert),"terms",flush=True)
            continue
        y = separator(rays,w,base)
        if y is None:
            print("UNRESOLVED",p[i],p[j],flush=True)
            counts["unresolved"] += 1
            continue
        L = primitive(tuple(sum(y[k:]) for k in range(N-1))+(0,))
        slope = dot(L,du)
        assert L[i]==L[j] and slope<0
        scores = [dot(L,u) for _,u,_ in products]
        assert min(scores)>=0
        print("SEPARATOR",n,p[i],p[j],"partition order",p,"L on normalized Schurs",L,
              "D'(1) coordinates",tuple(map(str,du)),"L(D'(1))",slope,flush=True)
        print("Divide L and scores by",-slope,"for slope -1.")
        grouped = defaultdict(list)
        for (ids,_,_),s in zip(products,scores):
            grouped[tuple(gens[g][0] for g in ids)].append(s)
        for pattern,ss in sorted(grouped.items()):
            hist = Counter(ss)
            print("scores",pattern,"count",len(ss),"zeros",hist[0],"min",min(ss),"max",max(ss),
                  "histogram" if len(hist)<=25 else "distinct",
                  sorted((str(x),v) for x,v in hist.items()) if len(hist)<=25 else len(hist))
        # At finite t use (2.8) exactly. Unitriangular orthogonalization of
        # Schurs gives the same monic Jacks as orthogonalization of monomials.
        dimcol = sp.Matrix([dims[a] for a in p])
        Lcol = sp.Matrix([ell*dims[a] for ell,a in zip(L,p)])
        for k in range(64):
            t = 1+sp.Rational(1,2**k)
            H = X*sp.diag(*(t**(-len(r))/z(r) for r in p))*X.T
            def values(a):
                row = sp.eye(N)[a,:]
                if a+1<N:
                    row[:,a+1:] = -H[a,a+1:]*H[a+1:,a+1:].inv()
                assert all(x==0 for x in (row*H)[:,a+1:])
                assert all(row[b]==0 or dominates(p[a],p[b]) for b in range(N))
                den = (row*dimcol)[0]
                assert den>0
                return (row*Lcol)[0]/den, tuple(row[b]*dimcol[b]/den for b in range(N))
            v1,u1 = values(i)
            v2,u2 = values(j)
            print("k",k,"t",t,"L(D(t))",v1-v2,flush=True)
            if v1<v2:
                print("EXACT COUNTEREXAMPLE","n=d",d,"sigma=1","tau",t,
                      "lambda",p[i],"mu",p[j],"separate scores",v1,v2,
                      "D(t) normalized-Schur coordinates",tuple(x-y for x,y in zip(u1,u2)),
                      "previous cover counts",dict(counts),flush=True)
                return True
        raise ArithmeticError("Verified negative slope; dyadic search bound reached")
    print("exact first-order classification",d,dict(counts),flush=True)
    return False

for d in range(4,9):
    if run(d):
        break
```
