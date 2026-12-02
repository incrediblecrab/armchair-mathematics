```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

R,Q = ring("q",sp.ZZ)
qvar = Q.as_expr()

def columns(k):
    r = k+3
    @cache
    def gb(n,j):
        if j==0 or j==n: return R.one
        return gb(n-1,j-1)+Q**j*gb(n-1,j)

    def mon(d):
        return [R((-1)**d * int(i==d)) for i in range(r+1)]

    def sub(h,v,d,m):
        for i in range(r+1):
            h[i] -= (-1)**d*m*sum(v[max(i-d,0):i+1])

    H = {}
    for d in (2,1,0):
        for j in reversed(range(k+1)):
            for a in range(2 if d==0 else 1):
                h = mon(k+2-d-j)
                for e,l in product(range(d,3),range(j,k+1)):
                    gap = e+l-d-j
                    if gap:
                        m = gb(k-j,l-j)*Q**((k-l)*(e-d))
                        sub(h,H[e,l,a if e==0 else 0],gap,m*(a if (d,e)==(0,1) else 1))
                H[d,j,a] = h
    out = [mon(r)] + [[R.zero]*(r+1) for _ in range(3)]
    for d,j in product(range(3),range(k+1)):
        m = gb(k,j)*Q**((k-j)*(d+1))
        v = H[d,j,0]
        sub(out[(1,2,0)[d]],v,d+j+1,m)
        if d==0:
            sub(out[3],[a-b for a,b in zip(H[d,j,1],v)],j+1,m)
    gs=[]
    for h in out:
        assert h[r]==0 and h[:r]==h[:r][::-1]
        g=[]
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
        gs.append(g)
    return gs

# Normalize the affine form by n and write u=1/n,v=L/n,w=I/n.
# De Bruijn-Erdos gives v>=1; 2v<=w<=q+1. Relax 0<u<=1/3 to a closed interval.
# Vertex coordinates below are 6*(u,1,v,w).
vertices = [(u,6,v,w) for u in (0,2) for v,w in ((6,12),(6,6*(Q+1)),(3*(Q+1),6*(Q+1)))]
def vpolys(k):
    cols=columns(k)
    return [[sum(a*b for a,b in zip(v,row)) for row in zip(*cols)] for v in vertices]

def clear_eval(g,num,den):
    return sum(c*num**i*den**(len(g)-1-i) for i,c in enumerate(g))

def threshold(polys):
    ps=[sp.Poly(p.as_expr(),qvar) for p in polys]
    if any(p.is_zero or p.LC()<=0 for p in ps): return None
    def works(q0):
        return all(min(p.shift(q0).all_coeffs())>0 for p in ps)
    hi=2
    while not works(hi):
        hi*=2
        if hi>2**16: return None
    lo=1
    while hi-lo>1:
        mid=(hi+lo)//2
        if works(mid): hi=mid
        else: lo=mid
    return hi

for k in (2,4):
    agg=vpolys(k)
    dg=len(agg[0])-1
    print("k",k,"leading coefficient positivity threshold",threshold([g[-1] for g in agg]))
    tests = [(3,4,-1),(2,3,-1),(1,2,-1)] if k==2 else [(3,8,-1),(7,19,-1),(4,11,-1),(1,3,-1),(1,1,1),(3,2,1)]
    for a,b,sgn in tests:
        print("  s",Fraction(a,b),"sign",sgn,"all six shifted-positive starting at q =",
              threshold([sgn*clear_eval(g,-a*Q,b) for g in agg]))
    # Search for field-dependent separators in the same outer polytope.
    # This portion uses only integer inequalities and also tests non-prime-power q.
    missing=[]
    sample={}
    for q in range(2,257):
        gv=[[int(c.evaluate(Q,q)) for c in g] for g in agg]
        assert all(g[-1]>0 for g in gv)
        grid=256
        def ok(m,sgn):
            return all(sgn*clear_eval(g,-m*q,grid)>0 for g in gv)
        neg=next((m for m in range(1,grid+1) if ok(m,-1)),None)
        pos=None if neg is None or k==2 else next((m for m in range(neg+1,4*grid+1) if ok(m,1)),None)
        if neg is None or (k==4 and pos is None): missing.append(q)
        if q in (2,3,4,5,7,9,13,19,32,64,128,256): sample[q]=(neg,pos)
    print("  q with failed mesh separation in relaxation",missing)
    print("  first separating grid indices in units q/256:",sample)
```
