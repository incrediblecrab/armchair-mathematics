```python
from math import comb, prod
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from functools import cache
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

U = (1,5,15,30,45,51,45,30,15,5,1)

@cache
def mac(i,n):
    if i == 0:
        return 5*bool(n)
    out = 0
    for k in range(i,0,-1):
        if not n:
            break
        t = k
        while comb(t+1,k)<=n:
            t += 1
        n -= comb(t,k)
        out += comb(t+1,k+1)
    return out

@cache
def maxima(d):
    return tuple(s[-1] for s in reversed(list(combinations_with_replacement(range(5),d))))

def lex(h):
    A = Counter({(0,0):1})
    for d in range(1,12):
        lo = h[d] if d<=10 else 0
        hi = mac(d-1,h[d-1])
        assert lo<=hi
        for v in maxima(d)[lo:hi]:
            for i in range(1,v+2):
                A[i,d+i-1] += comb(v,i-1)
    return A

def pure_check(T):
    S = {k:Fraction(n) for k,n in T.items() if n}
    terms = 0
    while S:
        ds = [min((j for i,j in S if i==k),default=None) for k in range(6)]
        if None in ds or any(a>=b for a,b in zip(ds,ds[1:])):
            return False,terms
        den = [prod(abs(d-e) for k,e in enumerate(ds) if k!=i) for i,d in enumerate(ds)]
        f = min(S[i,d]*den[i] for i,d in enumerate(ds))
        for i,d in enumerate(ds):
            S[i,d] -= f/den[i]
            if not S[i,d]:
                del S[i,d]
        terms += 1
    return True,terms

def triangles(v,e):
    ed = set(sorted(combinations(range(v),2),key=lambda p:p[::-1])[:e])
    return sum(all(p in ed for p in combinations(t,2)) for t in combinations(range(v),3))

def run(h,v=5,seconds=25):
    hb = tuple(u-y for u,y in zip(U,reversed(h)))
    LT = [lex(hb),lex(h)]
    lower,upper,integer = [],[],[]
    entries = []
    ri,ci,va,rlo,rhi = [],[],[],[],[]
    def var(lo,hi,integral):
        n = len(lower)
        lower.append(lo); upper.append(hi); integer.append(integral)
        return n
    def row(coeff,lo,hi):
        r = len(rlo)
        rlo.append(lo); rhi.append(hi)
        for k,x in coeff.items():
            if x:
                ri.append(r); ci.append(k); va.append(x)
    for side,L in enumerate(LT):
        T = {}
        for (i,j),n in L.items():
            lo,hi = 0,n
            if i==0:
                lo=hi=1
            if side==0 and i==1:
                lo=hi=12*int(j==3)
            if side==1 and i==5:
                lo=hi=7*int(j==12)
            if hi:
                assert hi<=n
                T[i,j] = var(lo,hi,1)
        entries.append(T)
        for j in range(16):
            prefix,constant = {},0
            for i in range(6):
                prefix = {k:-x for k,x in prefix.items()}
                constant = L[i,j]-constant
                if (i,j) in T:
                    prefix[T[i,j]] = -1
                row(prefix,-constant,-constant if i==5 else np.inf)

    # Real pure weights, integer Betti entries. A successful answer is
    # rechecked with rational greedy decomposition, without this solver.
    for T in entries:
        supports = [[j for k,j in sorted(T) if k==i] for i in range(6)]
        eq = {ij:{col:-1} for ij,col in T.items()}
        for ds in product(*supports):
            if any(a>=b for a,b in zip(ds,ds[1:])):
                continue
            c = var(0,1,0)
            n = prod(ds[1:])
            for i,d in enumerate(ds):
                eq[i,d][c] = n/prod(abs(d-e) for k,e in enumerate(ds) if i!=k)
        for coeff in eq.values():
            row(coeff,0,0)

    edges = range(comb(v,2)+1)
    selectors = [var(0,1,1) for e in edges]
    tri = var(0,comb(v,3),1)
    row({s:1 for s in selectors},1,1)
    row({tri:1,**{s:-triangles(v,e) for e,s in enumerate(selectors)}},-np.inf,0)
    q_const = (1,v,0,0,0,0)
    q_coeff = ({},{},{s:e for e,s in enumerate(selectors)},{tri:1},{},{})
    for j in range(1,16):
        m,r = divmod(j,3)
        for i in range(1,6):
            coeff = {}
            if (i,j) in entries[0]:
                coeff[entries[0][i,j]] = 1
            if (6-i,15-j) in entries[1]:
                coeff[entries[1][6-i,15-j]] = -1
            rhs = 0
            if not r and i in (m,m+1):
                rhs = (comb(5,m) if i==m else 0)-q_const[5-m]
                coeff.update(q_coeff[5-m])
            row(coeff,rhs,rhs)

    M = coo_matrix((va,(ri,ci)),shape=(len(rlo),len(lower))).tocsc()
    constraints = LinearConstraint(M,rlo,rhi)
    opts = dict(time_limit=seconds,presolve=True)
    obj = np.zeros(len(lower))
    for flag in (False,True):
        res = milp(obj,integrality=integer if flag else None,
                   bounds=Bounds(lower,upper),constraints=constraints,options=opts)
        print("integer" if flag else "LP","status",res.status,res.message,flush=True)
        if res.x is None:
            return
        if not flag:
            continue
        Q = (1,v,sum(e*round(res.x[s]) for e,s in enumerate(selectors)),round(res.x[tri]),0,0)
        assert Q[3]<=triangles(v,Q[2])
        BT = [Counter({k:round(res.x[n]) for k,n in T.items() if round(res.x[n])}) for T in entries]
        for T,L in zip(BT,LT):
            assert all(x>0 for x in T.values())
            for j in range(16):
                inc = 0
                for i in range(6):
                    inc = L[i,j]-T[i,j]-inc
                    assert inc>=0
                assert inc==0
        for i in range(1,6):
            for j in range(1,16):
                m,r = divmod(j,3)
                z = 0 if r else (comb(5,m)*(i==m)-Q[5-m]*(i in (m,m+1)))
                assert BT[0][i,j]-BT[1][6-i,15-j]==z
        checks = [pure_check(T) for T in BT]
        assert all(ok for ok,_ in checks)
        print("EXACT simultaneous tables; q:",Q,"positive rational pure summands:",checks)
        for label,T in zip("BC",BT):
            print(label,[[(j,n) for (k,j),n in sorted(T.items()) if k==i] for i in range(1,6)])

for label,h in (
    ("actual monomial control",(1,5,14,25,32,29,18,7,0,0,0)),
    ("displayed cap itself",(1,5,15,25,30,26,16,7,0,0,0)),
    ("no-quadric minimal formal corner",(1,5,15,11,11,12,12,7,0,0,0)),
    ("one-quadric minimal formal corner",(1,5,14,11,11,12,12,7,0,0,0)),
):
    print(label,h,flush=True)
    run(h,5 if h[2]==15 else 4)
```
