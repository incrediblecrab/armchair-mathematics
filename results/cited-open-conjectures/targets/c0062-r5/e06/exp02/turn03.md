```python
import sympy as sp
from itertools import product
from functools import lru_cache
from math import comb, prod

u,A,t = X = sp.symbols("u A t")
r = [1, 2-A*t-A-t**2, (A-1)*(t**2-t-1),
     t*(2*A*t**2+A*t-2*A-t**2-2*t),
     A*t*(A*t+A+2*t**2-t-2), A*t*(A*t+A+t**3+t**2-t),
     -A*t**3*(t+1)*(A*t+A-1)]
P = sp.Poly(sum(c*u**i for i,c in enumerate(r)),*X)
origin = (0,0,0)

def key(p):
    return tuple(sorted((m,int(c)) for m,c in p.items() if c))

def coord(m,i,v):
    return m[:i]+(v,)+m[i+1:]

@lru_cache(None)
def solve(p,h):
    if not p:
        return ()
    if h == 0:
        return ((origin,p),) if min(c for m,c in p)>0 else None
    for v in product(range(h+1),repeat=3):
        if sum(v)==h and (-1)**h*sum(c*prod(comb(b,j) for b,j in zip(m,v)) for m,c in p)<0:
            return None
    for pt in product((0,1,2),repeat=3):
        if sum(c*prod(z**v for z,v in zip(pt,m))*2**(sum(max(mm[i] for mm,cc in p) for i in range(3))-sum(m)) for m,c in p)<0:
            return None
    for i in range(3):
        lo,hi = min(m[i] for m,c in p),max(m[i] for m,c in p)
        if lo==hi:
            continue
        ev = {}
        for m,c in p:
            b = coord(m,i,0)
            ev[b] = ev.get(b,0)+c
        sub = solve(key(ev),h)
        if sub is None:
            continue
        for anchor in range(hi,lo-1,-1):
            # f = x^anchor f(1) + (1-x)g, by telescoping monomials.
            g = {}
            for m,c in p:
                z = m[i]
                for b in range(min(z,anchor),max(z,anchor)):
                    n = coord(m,i,b)
                    g[n] = g.get(n,0)+(c if z<anchor else -c)
            rem = solve(key(g),h-1)
            if rem is not None:
                return tuple((v,tuple((coord(m,i,m[i]+anchor),c) for m,c in f)) for v,f in sub) + tuple((coord(v,i,v[i]+1),f) for v,f in rem)
    return None

def display(Q,cert):
    out = {}
    for v,f in cert:
        out[v] = out.get(v,0)+sum(c*prod(x**j for x,j in zip(X,m)) for m,c in f)
    assert sp.Poly(sum(f*prod((1-x)**j for x,j in zip(X,v)) for v,f in out.items()),*X)==Q
    for v,f in sorted(out.items()):
        assert min(sp.Poly(f,*X).coeffs())>0
        print(v,sp.factor(f))
    print("identity verified over ZZ",flush=True)

for us,aa in ((0,0),(1,0),(0,1),(1,1)):
    Q = sp.Poly(P.as_expr().subs({u:u*t**us,A:A*t**aa},simultaneous=True),*X)
    sol = solve(key(Q.as_dict()),3)
    print("telescoping shifts",us,aa,"success",sol is not None,flush=True)
    if sol is not None:
        display(Q,sol)
        break
else:
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import coo_matrix
    Q = P
    deg = Q.degree_list()
    rows = list(product(*(range(n+1) for n in deg)))
    ix = {m:j for j,m in enumerate(rows)}
    rhs = np.array([int(Q.coeff_monomial(m)) for m in rows])
    cols,rr,cc,vals,ub = [],[],[],[],[]
    for v in product(range(4),repeat=3):
        if sum(v)!=3:
            continue
        cap = -sum(int(c)*prod(comb(b,j) for b,j in zip(m,v)) for m,c in Q.terms())
        if not cap:
            continue
        assert cap>0
        atom = [(h,(-1)**sum(h)*prod(comb(j,z) for j,z in zip(v,h)))
                for h in product(*(range(j+1) for j in v))]
        for m in product(*(range(n+1-j) for n,j in zip(deg,v))):
            j = len(cols)
            cols.append((m,v)); ub.append(cap)
            for h,c in atom:
                rr.append(ix[tuple(b+z for b,z in zip(m,h))]); cc.append(j); vals.append(c)
    mat = coo_matrix((vals,(rr,cc)),shape=(len(rows),len(cols))).tocsc()
    ans = milp(np.zeros(len(cols)), integrality=np.ones(len(cols)), bounds=Bounds(0,ub),
               constraints=LinearConstraint(mat,rhs,rhs),options={"time_limit":100})
    print("integer feasibility:",ans.message,flush=True)
    if ans.x is not None:
        sol = [(v,((m,round(x)),)) for (m,v),x in zip(cols,ans.x) if x>0.5]
        display(Q,sol)
```
