```python
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, lcm, prod
import hashlib, json, time
import numpy as np
import sympy as S
from scipy.optimize import linprog
from sympy.matrices.normalforms import hermite_normal_form

# Self-contained: no files from an earlier run are needed.
def prim(v):
    v = tuple(map(int, v))
    g = gcd(*v)
    return tuple(x//g for x in v) if g else v

def qp(v):
    d = lcm(*(int(S.denom(x)) for x in v))
    return prim([d*x for x in v])

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def maximal(ms):
    ms = set(ms)
    return sorted(m for m in ms if not any(n!=m and n&m==m for n in ms))

def rkfun(V):
    @cache
    def basis(m):
        if not m:
            return ()
        b = m & -m
        old = basis(m^b)
        x = tuple(V[b.bit_length()-1])
        for j,y in old:
            if x[j]:
                x = prim([y[j]*a-x[j]*c for a,c in zip(x,y)])
        if not any(x):
            return old
        j = next(i for i,t in enumerate(x) if t)
        return tuple(sorted(old+((j,x),)))
    return lambda m: len(basis(m))

def lattice_kernel(E):
    B = S.Matrix.hstack(*E.nullspace())
    den = lcm(*(int(S.denom(x)) for x in B))
    L = (den*B).applyfunc(int)
    # L*a is integral iff H.T*a is integral, since the columns
    # of H are a Z-basis of the column lattice of L.T.
    H = hermite_normal_form(L.T)
    Z = L*H.T.inv()
    assert all(x.is_Integer for x in Z) and E*Z==S.zeros(E.rows,Z.cols)
    return Z

def joint(order):
    pts = [(i,j) for i in range(11) for j in range(11-i)]
    h = dict(zip(pts,np.vstack((np.zeros((1,65),dtype=int),np.eye(65,dtype=int)))))
    sides = [[(i,0) for i in range(11)],[(10-i,i) for i in range(11)],
             [(0,i) for i in range(11)]]
    eq,gaps,rh = [],[],[]
    for k,(side,blocks) in enumerate(zip(sides,[(5,5),order,(2,)*5])):
        inc = [h[b]-h[a] for a,b in zip(side,side[1:])]
        cuts = set(np.cumsum(blocks)[:-1])
        for i in range(1,10):
            (gaps if i in cuts else eq).append(inc[i-1]-inc[i])
        if k<2:
            eq.append(inc[-1])
        else:
            bottom = inc[-1]
    for u,v in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
        for i,j in pts:
            a,b,c = (i+u[0],j+u[1]),(i+v[0],j+v[1]),(i+u[0]+v[0],j+u[1]+v[1])
            if a in h and b in h and c in h:
                rh.append(h[a]+h[b]-h[i,j]-h[c])
    assert len(rh)==135 and len(gaps)==8
    E,R,G = [S.Matrix(np.array(x).tolist()) for x in (eq,rh+gaps+[bottom],gaps+[bottom])]
    B = S.Matrix.hstack(*E.nullspace())
    D = R*B
    m,n = D.shape
    L = linprog(np.r_[np.zeros(n),-np.ones(m)],A_ub=np.c_[-np.array(D,float),np.eye(m)],
                b_ub=np.zeros(m),bounds=[(None,None)]*n+[(0,1)]*m,method="highs")
    assert L.success
    rat = lambda xs:S.Matrix([S.Rational(float(x)).limit_denominator(10**6) for x in xs])
    s = D*rat(L.x[:n])
    assert min(s)>=0
    F = [i for i,x in enumerate(s) if x==0]
    D0 = D[F,:]
    L = linprog(np.zeros(len(F)),A_eq=np.array(D0.T,float),b_eq=np.zeros(n),
                bounds=(1,None),method="highs")
    assert L.success
    w = rat(L.x)
    assert min(w)>0 and D0.T*w==S.zeros(n,1)
    Z = lattice_kernel(E.col_join(R[F,:]))
    return sorted({prim(r) for r in (R*Z).tolist() if any(r)}), G*Z

def dd(normals):
    rows = sorted({prim(r) for r in normals if any(r)})
    d = len(rows[0])
    piv = list(S.Matrix(rows).T.rref()[1])
    assert len(piv)==d
    U = S.Matrix([rows[j] for j in piv]).inv()
    rays = [(qp(U.col(j)),((1<<d)-1)^(1<<j)) for j in range(d)]
    pending = [r for i,r in enumerate(rows) if i not in piv]
    bit = 1<<d
    while pending:
        choices = []
        for r in pending:
            vs = [dot(r,v) for v,_ in rays]
            n,p = sum(z<0 for z in vs),sum(z>0 for z in vs)
            if n:
                assert p
                choices.append((n*p,n,r,vs))
        if not choices:
            break
        _,_,r,vs = min(choices)
        pending = [q[2] for q in choices if q[2]!=r]
        nxt = [(v,s|(bit if vs[i]==0 else 0)) for i,(v,s) in enumerate(rays) if vs[i]>=0]
        for i,(p,pi) in enumerate(rays):
            if vs[i]<=0:
                continue
            for j,(n,nj) in enumerate(rays):
                if vs[j]>=0:
                    continue
                z = pi&nj
                if z.bit_count()<d-2 or any(k!=i and k!=j and s&z==z for k,(_,s) in enumerate(rays)):
                    continue
                nxt.append((prim([vs[i]*b-vs[j]*a for a,b in zip(p,n)]),z|bit))
        rays = nxt
        bit <<= 1
    V = sorted(v for v,_ in rays)
    assert len(set(V))==len(V) and all(dot(r,v)>=0 for r in rows for v in V)
    return V

def module(V,A):
    # Compute the height-one module of strictly interior lattice points.
    # A pulling triangulation covers the cone. In each relatively open
    # interior simplex cell, subtract ray multiples until coefficients
    # belong to (0,1]; HNF enumerates that box without a gap cutoff.
    m = (1<<len(V))-1
    masks = []
    for a in A:
        sl = [dot(a,v) for v in V]
        assert min(sl)>=0
        z = sum(1<<j for j,t in enumerate(sl) if not t)
        if z!=m:
            masks.append(z)
    facets = maximal(masks)
    rk = rkfun(V)
    @cache
    def triang(z):
        if z.bit_count()==rk(z):
            return (z,)
        p = z & -z
        ff = maximal(f&z for f in facets if f&z!=z)
        assert ff and all(rk(f)==rk(z)-1 for f in ff)
        return tuple(sorted({p|s for f in ff if not f&p for s in triang(f)}))
    top = triang(m)
    cells = set()
    for s in top:
        assert s.bit_count()==rk(m)
        z=s
        while z:
            if not any(z&f==z for f in facets):
                cells.add(z)
            z=(z-1)&s
    cand=set()
    maxind=0
    for z in sorted(cells):
        M=S.Matrix([V[j] for j in bits(z)])
        H=hermite_normal_form(M)
        k=M.rows
        assert H.shape==(k,k)
        ds=[int(H[j,j]) for j in range(k)]
        D=prod(ds)
        maxind=max(maxind,D)
        if D==1:
            cand.add(tuple(int(sum(col)) for col in M.columnspace()) if False
                     else tuple(map(int,(S.ones(1,k)*M))))
            continue
        N=D*H.T.inv()
        assert all(t.is_Integer for t in N)
        box=set()
        for u in product(*(range(d) for d in ds)):
            w=S.Matrix([int(a)%D or D for a in N*S.Matrix(u)])
            v=M.T*w
            assert all(int(a)%D==0 for a in v)
            box.add(tuple(int(a)//D for a in v))
        assert len(box)==D
        cand.update(box)
    sl={v:tuple(dot(a,v) for a in A) for v in cand}
    keep=[]
    for v in sorted(cand,key=lambda x:(sum(sl[x]),x)):
        if not any(all(a<=b for a,b in zip(sl[u],sl[v])) for u in keep):
            keep.append(v)
    return keep,(len(top),len(cells),maxind,len(cand))

def partitions(order,p):
    def expand(blocks,g,bot):
        levels=[bot]
        for x in reversed(g):
            levels.append(levels[-1]+x)
        return tuple(v for v,k in zip(reversed(levels),blocks) for _ in range(k))
    lam=expand((5,5),p[:1],0)
    mu=expand(order,p[1:4],0)
    nu=expand((2,)*5,p[4:8],p[8])
    assert sum(lam)+sum(mu)==sum(nu)
    return lam,mu,nu

def tableaux(order,p,scale=1,witness=False):
    lam,mu,nu=(tuple(scale*t for t in x) for x in partitions(order,p))
    content=tuple(a for a in lam if a)
    # Use skew shape nu/mu, content lambda. Each transition inserts all
    # copies of one letter as an interlacing horizontal strip. The prefix
    # bound implements the reverse-row lattice word, including within rows.
    n,L=len(nu),len(content)
    def strips(i,x,prev):
        left=L-i-1
        lo=[max(0,(nu[r] if r<=i else nu[r+left] if r+left<n else 0)-x[r])
            for r in range(n)]
        hi=[min(nu[r],x[r-1] if r else nu[r])-x[r] for r in range(n)]
        if any(a>b for a,b in zip(lo,hi)):
            return
        goal=content[i]
        low=[0]*(n+1)
        high=low.copy()
        pref=low.copy()
        for r in range(n-1,-1,-1):
            low[r]=low[r+1]+lo[r]
            high[r]=high[r+1]+hi[r]
        for r in range(n):
            pref[r+1]=pref[r]+prev[r]
        def rec(r,used,z):
            if r==n:
                if used==goal:
                    yield tuple(z)
                return
            bot=max(lo[r],goal-used-high[r+1])
            top=min(hi[r],goal-used-low[r+1],pref[r]-used if i else goal)
            for a in range(bot,top+1):
                yield from rec(r+1,used+a,z+[a])
        yield from rec(0,0,[])
    @cache
    def solve(i,x,prev):
        if i==L:
            return int(x==nu)
        return sum(solve(i+1,tuple(a+b for a,b in zip(x,z)),z) for z in strips(i,x,prev))
    start=(0,)*n
    ans=solve(0,mu,start)
    if witness:
        out=[]
        def walk(i,x,prev,path):
            if i==L:
                out.append(tuple(tuple(z[r] for z in path) for r in range(n)))
                return
            for z in strips(i,x,prev):
                y=tuple(a+b for a,b in zip(x,z))
                if solve(i+1,y,z):
                    walk(i+1,y,z,path+[z])
        walk(0,mu,start,[])
        assert len(set(out))==ans
        return out
    return ans

def run(order):
    tag=''.join(map(str,order))
    A,T=joint(order)
    V=dd(A)
    P=[tuple(map(int,r)) for r in (S.Matrix(V)*T.T).tolist()]
    Q=[p[:-1] for p in P]
    assert all(min(p)>=0 and any(q) for p,q in zip(P,Q))
    facets=dd(Q)
    fm=[sum(1<<j for j,q in enumerate(Q) if dot(a,q)==0) for a in facets]
    full=(1<<len(V))-1
    rk,brk=rkfun(V),rkfun(Q)
    assert rk(full)-brk(full)==3 and brk(full)==8 and all(brk(z)==7 for z in fm)
    faces={full}
    todo=[full]
    while todo:
        m=todo.pop()
        for f in fm:
            z=m&f
            if z not in faces:
                faces.add(z)
                todo.append(z)
    dims={z:(brk(z),rk(z)-brk(z)) for z in faces if z!=full}
    targets=sorted(z for z,(b,d) in dims.items() if d>=2)
    print(tag,"rays/facets",len(V),len(facets),"proper-face fiber dims",
          sorted(Counter(d for b,d in dims.values()).items()),
          "target (boundary dim,fiber dim)",sorted(Counter(dims[z] for z in targets).items()),flush=True)
    records=[]
    total=Counter()
    for z in targets:
        b,d=dims[z]
        if d==2:
            rays=[V[j] for j in bits(z)]
            gens,stats=module(rays,A)
            weights=[tuple(map(int,T*S.Matrix(x))) for x in gens]
        else:
            assert d==3
            rays=sorted({prim(P[next(bits(m))]) for m,(bd,_) in dims.items() if bd==1 and m&z==m})
            weights,stats=module(rays,[a+(0,) for a in facets])
        vals=[]
        for p in weights:
            c=tableaux(order,p)
            assert c>0
            vals.append(c)
            if c<=3:
                print("LOW",tag,z,"dim",d,"gaps+bottom",p,"partitions",partitions(order,p),
                      "base row counts",tableaux(order,p,witness=True),
                      "C(1..4)",[tableaux(order,p,M) for M in range(1,5)],flush=True)
        rec=sorted(zip(weights,vals))
        records.append((z,b,d,stats,rec))
        total.update(vals)
        print(tag,"mask",z,"b,d",b,d,"simplices/interior cells/max index/box candidates",stats,
              "minimal-generator LR counts",sorted(Counter(vals).items()),"min witness",min(zip(vals,weights)),flush=True)
    digest=hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest()
    print("DONE",tag,"generator histogram",sorted(total.items()),"records SHA256",digest,flush=True)

for order in [(2,3,3,2),(2,3,2,3),(3,2,3,2),(2,2,3,3),(3,2,2,3),(3,3,2,2)]:
    run(order)
```
