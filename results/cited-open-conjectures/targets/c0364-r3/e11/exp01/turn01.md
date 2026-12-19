```python
from itertools import permutations, accumulate
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from importlib.util import find_spec
from shutil import which
import base64, json, zlib
import numpy as np
import sympy as S
from scipy.optimize import linprog

print("Hilbert-basis tools:", {p: which(p) for p in ("normaliz", "4ti2-zsolve", "zsolve", "sage")},
      "PyNormaliz:", find_spec("PyNormaliz") is not None, flush=True)

def primitive(row):
    d = lcm(*(int(S.denom(v)) for v in row))
    a = tuple(int(v*d) for v in row)
    k = reduce(gcd, a, 0)
    return tuple(v//k for v in a) if k else a

def rats(x):
    return [Fraction(float(v)).limit_denominator(10**6) for v in x]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def exact_point(A, rhs):
    a = np.asarray(A, dtype=float)
    res = linprog(np.zeros(a.shape[1]), A_ub=-a, b_ub=-np.array(rhs, dtype=float),
                  bounds=(None,None), method="highs")
    if not res.success:
        assert res.status == 2, res.message
        return None
    x = rats(res.x)
    assert all(dot(r,x) >= b for r,b in zip(A,rhs))
    return x

def trim(A):
    active = set(A)
    for r in sorted(A, key=lambda a: (-sum(map(abs,a)),a)):
        others = sorted(active-{r})
        if not others:
            continue
        a = np.asarray(others, dtype=float)
        f = linprog(np.ones(len(others)), A_eq=a.T, b_eq=r, bounds=(0,None), method="highs")
        if f.status == 2:
            continue
        assert f.success, f.message
        ii = np.flatnonzero(f.x > 1e-9)
        rows = [others[i] for i in ii]
        w = rats(f.x[ii])
        if not all(dot(w,c)==v for c,v in zip(zip(*rows),r)):
            w = list(S.Matrix(rows).T.gauss_jordan_solve(S.Matrix(r))[0])
        assert all(t>=0 for t in w) and all(dot(w,c)==v for c,v in zip(zip(*rows),r))
        active.remove(r)
    return sorted(active)

def project(A, k):
    A = trim(A)
    history = [len(A)]
    while k:
        j = min(range(k), key=lambda i: sum(r[i]>0 for r in A)*sum(r[i]<0 for r in A))
        pos = [r for r in A if r[j]>0]
        neg = [r for r in A if r[j]<0]
        out = {r[:j]+r[j+1:] for r in A if r[j]==0}
        for p in pos:
            for n in neg:
                v = tuple(p[j]*b-n[j]*a for a,b in zip(p,n))
                v = v[:j]+v[j+1:]
                if any(v):
                    d = reduce(gcd,v)
                    out.add(tuple(x//abs(d) for x in v))
        A = trim(out)
        k -= 1
        history.append(len(A))
    for i,r in enumerate(A):
        others = A[:i]+A[i+1:]
        assert exact_point(others+[tuple(-v for v in r)], [0]*len(others)+[1]) is not None
    return A,history

def hive_model(order):
    n = 10
    pts = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    interior = [p for p in pts if min(p)>0 and sum(p)<n]
    m = len(interior)
    E = S.eye(m+8)
    z = S.zeros(1,m+8)
    def increments(blocks,start):
        cuts = list(accumulate(blocks))[:-1]
        return [sum((E[m+start+j,:] for j,c in enumerate(cuts) if i<c),z)
                for i in range(n)]
    la = increments((5,5),0)
    mu = increments(order,1)
    nu = increments((2,2,2,2,2),4)
    shift = (sum(la,z)+sum(mu,z)-sum(nu,z))/10
    nu = [v+shift for v in nu]
    H = dict(zip(interior,[E[i,:] for i in range(m)]))
    H[0,0] = z
    for i in range(n):
        H[i+1,0] = H[i,0]+la[i]
        H[0,i+1] = H[0,i]+nu[i]
    for i in range(n):
        p = n-i-1,i+1
        v = H[n-i,i]+mu[i]
        assert p not in H or H[p]==v
        H[p] = v
    dirs = [(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
    N = {p:{(p[0]+u,p[1]+v) for u,v in dirs} & set(pts) for p in pts}
    R = []
    for p in pts:
        for q in N[p]:
            opp = N[p]&N[q]
            if p<q and len(opp)==2:
                a,b = opp
                R.append(primitive(H[p]+H[q]-H[a]-H[b]))
    assert len(R)==135
    R.extend(tuple(int(i==m+j) for i in range(m+8)) for j in range(8))
    R = set(r for r in R if any(r))
    free = list(range(m+8))
    lift = E
    while True:
        killed = [r for r in R if tuple(-x for x in r) in R]
        if not killed:
            if exact_point(list(R),[1]*len(R)) is not None:
                break
            rr = sorted(R)
            a = np.asarray(rr,dtype=float)
            f = linprog(np.zeros(len(rr)),A_eq=np.vstack((a.T,np.ones(len(rr)))),
                        b_eq=[0]*a.shape[1]+[1],bounds=(0,None),method="highs")
            assert f.success
            ix = np.flatnonzero(f.x>1e-9)
            killed = [rr[i] for i in ix]
            w = rats(f.x[ix])
            assert min(w)>0 and all(dot(col,w)==0 for col in zip(*killed))
        B,piv = S.Matrix(killed).rref()
        keep = [i for i in range(len(free)) if i not in piv]
        T = S.zeros(len(free),len(keep))
        for j,i in enumerate(keep):
            T[i,j] = 1
        for j,i in enumerate(piv):
            T[i,:] = -B[j,keep]
        lift = lift*T
        free = [free[i] for i in keep]
        R = {primitive(row) for row in (S.Matrix(sorted(R))*T).tolist() if any(row)}
    return sorted(R),free,lift,interior

models = {}
packed = {}
for order in sorted(set(permutations((3,3,2,2)))):
    R,free,lift,interior = hive_model(order)
    m = len(interior)
    assert free[-8:]==list(range(m,m+8)), ("dependent gaps",order,free)
    k = len(free)-8
    A,history = project(R,k)
    label = ''.join(map(str,order))
    models[label] = (R,free,lift,A)
    packed[label] = A
    print(label, "relative-interior fiber dimension", k, "free hive coordinates",
          [interior[i] for i in free[:k]], "rows before reduction",len(R),
          "facet counts before/after each projection",history, flush=True)

data = json.dumps(packed,separators=(',',':')).encode()
print("Exact gap facets (zlib/base85 JSON; gaps ordered lambda,mu[1:3],nu[1:4]):",
      base64.b85encode(zlib.compress(data,9)).decode())
```
