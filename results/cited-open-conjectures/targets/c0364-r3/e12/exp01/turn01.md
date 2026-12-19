```python
from pathlib import Path
from tempfile import mkdtemp
import sys, json

work = Path(mkdtemp(prefix="ktt_faces_", dir=".")).resolve()
src = r'''
import math
from functools import cache
from collections import Counter
import sympy as S
import numpy as np
from scipy.optimize import linprog

def prim(v):
    v = tuple(map(int, v))
    g = math.gcd(*v)
    return tuple(x//g for x in v) if g else v

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def qprim(v):
    den = math.lcm(*(int(S.denom(x)) for x in v))
    return prim([x*den for x in v])

def egcd(a,b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,s,t = egcd(b, a%b)
    return g,t,s-(a//b)*t

def kernel_lattice(E):
    # The free coordinates in SymPy's nullspace basis are original coordinates.
    B = S.Matrix.hstack(*E.nullspace())
    T = S.eye(B.cols)
    for i in range(B.rows):
        v = list(B.row(i)*T)
        m = math.lcm(*(int(S.denom(x)) for x in v))
        if m == 1:
            continue
        a = [int(x*m) for x in v]
        W = S.eye(len(a))
        j = next(j for j,x in enumerate(a) if x)
        W.col_swap(0,j)
        a[0],a[j] = a[j],a[0]
        for j in range(1,len(a)):
            if not a[j]:
                continue
            p,q = a[0],a[j]
            g,s,t = egcd(p,q)
            c,d = W.col(0), W.col(j)
            W[:,0],W[:,j] = s*c+t*d, (-q//g)*c+(p//g)*d
            a[0],a[j] = g,0
        W[:,0] = W.col(0)*(m//math.gcd(m,a[0]))
        T = T*W
    Z = B*T
    assert all(x.is_Integer for x in Z) and E*Z == S.zeros(E.rows,Z.cols)
    return Z

def hive_system(order):
    pts = [(i,j) for i in range(11) for j in range(11-i)]
    I = S.eye(len(pts)-1)
    h = {(0,0): S.zeros(1,I.cols)}
    h.update({p:I.row(i) for i,p in enumerate(pts[1:])})
    sides = [[(i,0) for i in range(11)],
             [(10-i,i) for i in range(11)],
             [(0,i) for i in range(11)]]
    eq,gaps = [],[]
    for k,(side,blocks) in enumerate(zip(sides,[(5,5),order,(2,)*5])):
        inc = [h[b]-h[a] for a,b in zip(side,side[1:])]
        cuts = set(np.cumsum(blocks)[:-1])
        for i in range(1,10):
            (gaps if i in cuts else eq).append(inc[i-1]-inc[i])
        if k<2:
            eq.append(inc[-1])  # lambda_10 = mu_10 = 0
        else:
            bottom = inc[-1]
    rh = []
    for u,v in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
        for i,j in pts:
            a,b,c = (i+u[0],j+u[1]),(i+v[0],j+v[1]),(i+u[0]+v[0],j+u[1]+v[1])
            if a in h and b in h and c in h:
                rh.append(h[a]+h[b]-h[i,j]-h[c])
    assert len(rh)==135 and len(gaps)==8
    stack = S.Matrix.vstack
    return stack(*eq), stack(*(rh+gaps+[bottom])), stack(*(gaps+[bottom]))

def forced_rows(E,R):
    B = S.Matrix.hstack(*E.nullspace())
    A = R*B
    af = np.array(A,dtype=float)
    m,n = af.shape
    lp = linprog(np.r_[np.zeros(n),-np.ones(m)],
                 A_ub=np.c_[-af,np.eye(m)], b_ub=np.zeros(m),
                 bounds=[(None,None)]*n+[(0,1)]*m, method="highs")
    assert lp.success, lp.message
    rational = lambda x: S.Rational(float(x)).limit_denominator(10**6)
    u = S.Matrix([rational(x) for x in lp.x[:n]])
    s = list(A*u)
    assert min(s)>=0
    F = [i for i,x in enumerate(s) if x==0]
    # The feasible rational u proves all other rows can be strict. A positive
    # dependence proves that every row in F vanishes throughout the cone.
    if F:
        AF = A[F,:]
        lp = linprog(np.zeros(len(F)), A_eq=np.array(AF.T,dtype=float),
                     b_eq=np.zeros(n), bounds=(1,None), method="highs")
        assert lp.success, lp.message
        w = S.Matrix([rational(x) for x in lp.x])
        assert min(w)>0 and AF.T*w==S.zeros(n,1)
    return F

def dd(normals):
    # Exact double description for a pointed full-dimensional cone.
    rows = sorted({prim(r) for r in normals if any(r)})
    d = len(rows[0])
    piv = list(S.Matrix(rows).T.rref()[1])
    assert len(piv)==d
    V = S.Matrix([rows[j] for j in piv]).inv()
    rays = [(qprim(V.col(j)), ((1<<d)-1) ^ (1<<j)) for j in range(d)]
    pending = [r for i,r in enumerate(rows) if i not in piv]
    bit = 1<<d
    while pending:
        choices = []
        for r in pending:
            vals = [dot(r,v) for v,_ in rays]
            nn,np_ = sum(z<0 for z in vals),sum(z>0 for z in vals)
            if nn:
                assert np_
                choices.append((nn*np_,nn,r,vals))
        if not choices:
            break
        _,_,r,vals = min(choices)
        pending = [c[2] for c in choices if c[2]!=r]
        pos = [i for i,z in enumerate(vals) if z>0]
        neg = [i for i,z in enumerate(vals) if z<0]
        nxt = [(v, z | (bit if vals[i]==0 else 0))
               for i,(v,z) in enumerate(rays) if vals[i]>=0]
        for i in pos:
            p,pi = rays[i]
            for j in neg:
                n,nj = rays[j]
                common = pi & nj
                if common.bit_count()<d-2:
                    continue
                if any(k!=i and k!=j and (zk & common)==common
                       for k,(_,zk) in enumerate(rays)):
                    continue
                v = prim([vals[i]*b-vals[j]*a for a,b in zip(p,n)])
                nxt.append((v,common|bit))
        rays = nxt
        bit <<= 1
    V = sorted(v for v,_ in rays)
    assert len(V)==len(set(V)) and all(dot(r,v)>=0 for r in rows for v in V)
    return V

def rank_function(rows):
    @cache
    def basis(mask):
        if not mask:
            return ()
        b = mask & -mask
        old = basis(mask^b)
        x = tuple(rows[b.bit_length()-1])
        for j,v in old:
            if x[j]:
                x = prim([v[j]*a-x[j]*c for a,c in zip(x,v)])
        if not any(x):
            return old
        j = next(i for i,t in enumerate(x) if t)
        return tuple(sorted(old+((j,x),)))
    return lambda mask: len(basis(mask))

def make(order):
    E,R,G = hive_system(order)
    F = forced_rows(E,R)
    Z = kernel_lattice(E.col_join(R[F,:]))
    A,P = R*Z,G*Z
    V = dd(A.tolist())                 # primitive in the integral hive lattice
    P = [tuple(map(int,r)) for r in (S.Matrix(V)*P.T).tolist()]
    Q = [r[:-1] for r in P]            # eight gaps; ninth entry is nu_10
    assert all(any(q) and min(p)>=0 for p,q in zip(P,Q))
    facets = dd(Q)                     # rays of the dual projected cone
    masks = [sum(1<<j for j,q in enumerate(Q) if dot(u,q)==0) for u in facets]
    full = (1<<len(V))-1
    rk,brk = rank_function(V),rank_function(Q)
    assert brk(full)==8 and rk(full)==Z.cols
    assert all(brk(m)==7 for m in masks)
    seen,todo = {full},[full]
    while todo:
        m = todo.pop()
        for f in masks:
            z = m & f
            if z not in seen:
                seen.add(z)
                todo.append(z)
    census = Counter()
    targets = []
    for m in sorted(seen-{full}):
        b = brk(m)
        d = rk(m)-b
        census[b,d] += 1
        if d>=2:
            targets.append((m,b,d))
    print("order",order,"forced rhombi",sum(i<135 for i in F),
          "joint dimension/rays",Z.cols,len(V),"boundary facets",len(facets),
          "full fiber dimension",rk(full)-brk(full))
    print("proper faces by (boundary dimension,fiber dimension):",sorted(census.items()))
    print("target faces",len(targets),"by fiber dimension",sorted(Counter(t[2] for t in targets).items()))
    return dict(order=order,V=V,P=P,A=sorted({prim(row) for row in A.tolist() if any(row)}),
                facets=facets,masks=masks,targets=targets,Z=Z.tolist())
'''
(work/"faces.py").write_text(src)
sys.path.insert(0,str(work))
import faces
print("workspace",work,flush=True)
data = faces.make((2,3,3,2))
(work/"2332.json").write_text(json.dumps(data,default=int))
print("first target masks (joint rays in lexicographic order):",data["targets"][:10])
```
