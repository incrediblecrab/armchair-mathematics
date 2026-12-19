```python
from math import comb, prod
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from functools import cache
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

# Does the displayed cap still pass at the *lower* shadows when both
# linked tables must also lie in their rational pure-diagram cones?
U = (1,5,15,30,45,51,45,30,15,5,1)
a = (1,5,15,25,30,26,16,7,0,0,0)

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

def grow(i,n):
    return mac(i,n)-int(i>=2 and n>0)

edge = {(i,x):set(y for y in range(U[i+1]+1)
                   if y<=grow(i,x) and U[i]-x<=grow(9-i,U[i+1]-y))
        for i in range(10) for x in range(U[i]+1)}

P = {}
for d in range(1,12):
    mx = [s[-1] for s in reversed(list(combinations_with_replacement(range(5),d)))]
    for i in range(1,6):
        pref = [0]
        for x in mx:
            pref.append(pref[-1]+comb(x,i-1))
        P[d,i] = pref

def ek(H,i,j):
    if i==0:
        return int(j==0)
    d = j-i+1
    if not 1<=d<=11:
        return 0
    return P[d,i][mac(d-1,H[d-1])]-P[d,i][H[d] if d<=10 else 0]

def purecheck(T):
    S = {k:Fraction(n) for k,n in T.items() if n}
    terms = 0
    while S:
        ds = [min((j for i,j in S if i==k),default=None) for k in range(6)]
        if None in ds or any(x>=y for x,y in zip(ds,ds[1:])):
            return 0
        den = [prod(abs(d-e) for k,e in enumerate(ds) if k!=i) for i,d in enumerate(ds)]
        f = min(S[i,d]*den[i] for i,d in enumerate(ds))
        for i,d in enumerate(ds):
            S[i,d] -= f/den[i]
            if not S[i,d]:
                del S[i,d]
        terms += 1
    return terms

def add(A,B,c=1):
    for k,v in B.items():
        A[k] = A.get(k,0)+c*v
    return A

def triangles(v,e):
    ed = set(sorted(combinations(range(v),2),key=lambda p:p[::-1])[:e])
    return sum(all(p in ed for p in combinations(t,2)) for t in combinations(range(v),3))

def run(p,c2,limit):
    HH = []
    for x,y,z in product(range(a[3]+1),range(a[4]+1),range(a[5]+1)):
        h = (1,5,c2,x,y,z,p,7,0,0,0)
        if all(h[i+1] in edge[i,h[i]] for i in range(10)):
            HH.append(h)
    if not HH:
        return False
    dom = [sorted(set(h[d] for h in HH)) for d in range(11)]
    lower,upper,integer = [],[],[]
    rr,cc,vv,ll,uu = [],[],[],[],[]
    def var(lo,hi,integral):
        lower.append(lo); upper.append(hi); integer.append(integral)
        return len(lower)-1
    def row(expr,lo,hi):
        r = len(ll)
        c = expr.get(-1,0)
        ll.append(lo-c); uu.append(hi-c)
        for k,v in expr.items():
            if k!=-1 and v:
                rr.append(r); cc.append(k); vv.append(v)
    choose = {}
    for d,vals in enumerate(dom):
        if len(vals)>1:
            choose[d] = {n:var(0,1,1) for n in vals}
            row({k:1 for k in choose[d].values()},1,1)
    def term(side,d,fn):
        if d==11:
            return {-1:fn(0)}
        k = d if side==1 else 10-d
        vals = [fn(n if side==1 else U[d]-n) for n in dom[k]]
        base = vals[0]
        r = {-1:base}
        if k in choose:
            r.update({choose[k][n]:v-base for n,v in zip(dom[k],vals) if v!=base})
        return r
    tables = []
    for side in range(2):
        HS = HH if side else [tuple(u-n for u,n in zip(U,reversed(h))) for h in HH]
        for d in range(10):
            row(add(term(side,d+1,lambda n:n),term(side,d,lambda n:grow(d,n)),-1),
                -np.inf,0)
        T = {(0,0):var(1,1,1)}
        for j in range(1,16):
            pref = {}
            for i in range(1,6):
                d = j-i+1
                pref = {k:-v for k,v in pref.items()}
                if 1<=d<=11:
                    A = P[d,i]
                    add(pref,term(side,d-1,lambda n:A[mac(d-1,n)]))
                    add(pref,term(side,d,lambda n:A[n]),-1)
                hi = max(ek(H,i,j) for H in HS)
                lo = 0
                if side==0 and i==1:
                    lo=hi=12*int(j==3)
                elif side==1 and i==5:
                    lo=hi=7*int(j==12)
                if hi:
                    T[i,j] = var(lo,hi,1)
                    pref[T[i,j]] = -1
                row(pref,0,0 if i==5 else np.inf)
        tables.append(T)
        eq = {ij:{k:-1} for ij,k in T.items()}
        supports = [[j for i,j in T if i==k] for k in range(6)]
        for ds in product(*supports):
            if any(x>=y for x,y in zip(ds,ds[1:])):
                continue
            w = var(0,1,0)
            n = prod(ds[1:])
            for i,d in enumerate(ds):
                eq[i,d][w] = n/prod(abs(d-e) for k,e in enumerate(ds) if i!=k)
        for expr in eq.values():
            row(expr,0,0)
    faces = {(v,e):var(0,1,1) for v in range(c2-10,6) for e in range(comb(v,2)+1)}
    row({k:1 for k in faces.values()},1,1)
    f = var(0,10,1)
    row({f:1,**{k:-triangles(v,e) for (v,e),k in faces.items()}},-np.inf,0)
    Q = [{-1:1},{k:v for (v,e),k in faces.items()},
         {k:e for (v,e),k in faces.items()},{f:1},{},{}]
    for j in range(1,16):
        m,r = divmod(j,3)
        for i in range(1,6):
            expr = {}
            for T,key,sign in ((tables[0],(i,j),1),(tables[1],(6-i,15-j),-1)):
                if key in T:
                    expr[T[key]] = sign
            rhs = 0
            if not r and i in (m,m+1):
                add(expr,Q[5-m])
                rhs = comb(5,m)*int(i==m)
            row(expr,rhs,rhs)
    A = coo_matrix((vv,(rr,cc)),shape=(len(ll),len(lower))).tocsc()
    out = milp(np.zeros(len(lower)),integrality=integer,bounds=Bounds(lower,upper),
               constraints=LinearConstraint(A,ll,uu),options=dict(time_limit=limit,mip_rel_gap=0))
    if out.x is None:
        print("p,c2,status (solver diagnostic only)",p,c2,out.status,flush=True)
        return False
    h = tuple(max(dom[d],key=lambda n:out.x[choose[d][n]]) if d in choose
              else dom[d][0] for d in range(11))
    assert h in HH and sum(h)<=125 and all(n<=k for n,k in zip(h,a))
    hb = tuple(u-n for u,n in zip(U,reversed(h)))
    v,e = max(faces,key=lambda ve:out.x[faces[ve]])
    q = (1,v,e,round(out.x[f]),0,0)
    assert 0<=q[3]<=triangles(v,e)
    BT = [Counter({k:round(out.x[ix]) for k,ix in T.items() if round(out.x[ix])})
          for T in tables]
    for T,H in zip(BT,(hb,h)):
        for j in range(16):
            inc = 0
            for i in range(6):
                assert T[i,j]>=0
                inc = ek(H,i,j)-T[i,j]-inc
                assert inc>=0
            assert inc==0
    assert {j:n for (i,j),n in BT[0].items() if i==1}=={3:12}
    assert {j:n for (i,j),n in BT[1].items() if i==5}=={12:7}
    for j in range(1,16):
        m,r = divmod(j,3)
        for i in range(1,6):
            diff = 0 if r else comb(5,m)*(i==m)-q[5-m]*(i in (m,m+1))
            assert BT[0][i,j]-BT[1][6-i,15-j]==diff
    checks = [purecheck(T) for T in BT]
    assert all(checks)
    print("EXACT p,hC,length B,q,pure summands:",p,h,sum(hb),q,checks,flush=True)
    return True

for p in (12,13,14,15):
    if not run(p,15,32):
        run(p,14,25)
```
