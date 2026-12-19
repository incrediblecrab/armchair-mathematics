```python
from itertools import product
from math import comb, gcd
from fractions import Fraction as F
import sympy as sp

# Height-uniform screen. Ordinary h* monotonicity bounds E from below
# and X from above. For S, triangulate the fixed diagonal slice by pulling
# its integral vertices first. Its only possible nonintegral vertices are
# the three original half-spikes. No two share an edge: their midpoint
# is inside the base prism, and enlarging the hull cannot create that edge.
# Thus every tetrahedron has at most one half-integral vertex. Extend this
# triangulation to an enclosing lattice polytope by placing its vertices.
# In a half-open decomposition (generic point inside the original slice),
# each tetrahedron contributes a nonnegative numerator after multiplying
# by (1-t)^4(1+t)^2. This gives bounds 0 <= S_i <= S_i(enclosure).

def orb(w):
    a,b=w
    return ((a,b),(-b,a-b),(b-a,-a))
def cross(o,p,q):
    return (p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0])
def hull(points):
    v=sorted(set(points))
    if len(v)<2: return v
    def chain(v):
        s=[]
        for p in v:
            while len(s)>1 and cross(s[-2],s[-1],p)<=0: s.pop()
            s.append(p)
        return s
    return chain(v)[:-1]+chain(v[::-1])[:-1]
def pick(K):
    edges=list(zip(K,K[1:]+K[:1]))
    area2=sum(a*d-b*c for (a,b),(c,d) in edges)
    boundary=sum(gcd(c-a,d-b) for (a,b),(c,d) in edges)
    return lambda m:(area2*m*m+boundary*m)//2+1
def cv(d,N,i):
    return sum((-1)**k*comb(d+1,k)*N(i-k) for k in range(i+1))
def times(h,p,i):
    return sum(p[k]*h(i-k) for k in range(min(i,len(p)-1)+1))
def triangle(k):
    return orb((k,0))
def base(n,m):
    k=2*n*m
    return sum(a*comb(k+4-i,4) for i,a in enumerate((1,2,3,2,1)))
def norm(w):
    a,b=w
    return a*a-a*b+b*b
def extras(n,w):
    tri=orb(w)
    Kx=hull(triangle(2*n)+orb((n+1,n))+tri)
    # Half-spike ((n+1)/2,n/2) is the midpoint of a point in nT
    # and this integer point, including for n odd.
    Ks=hull(triangle(n)+orb(((n+2)//2,(n+1)//2))+tri)
    return pick(Kx),pick(Ks)

# The pure prism gives a lower bound for all mixed and unmixed hulls.
# Print exact symbolic nonnegativity certificates for the unmixed case:
# write n=2+x,H=2+y, and display the least monomial coefficient of each
# polynomial gap and its constant term. Lower X for trivial-rotation sign
# comes from the original prism.
x,y=sp.symbols('x y')
n,H=x+2,y+2
def b4(v):
    return (v+1)*(v+2)*(v+3)*(v+4)/24
def pureL(n,m):
    return sum(a*b4(2*n*m-i) for i,a in enumerate((1,2,3,2,1)))
def gaps(i,H,elow,xup,sup,xlo):
    B=times(lambda k:(1,H-1)[k] if k<2 else 0,[1,2,3,2,1],i)
    U=times(lambda k:(1,H-1)[k] if k<2 else 0,[1,0,1,0,1],i)
    return (elow-2*xup+B-3*(sup-U),elow-2*xup+B-3*U,
            elow+4*xlo+4*B-3*sup-6*U,elow+xlo-2*B)
# For an enclosure of S, (n+1)T works for both parities.
def polypr(m,n,H,area2,boundary):
    return (H*m+1)*(1+(area2*m*m+boundary*m)/2)
for i in (2,3,4):
    elow=cv(5,lambda m:(1+H*m)*pureL(n,m),i)
    # For unmixed X use the containing (2n+1)T prism.
    def hh(k,i):
        return cv(3,lambda m:polypr(m,n,H,3*k*k,3*k),i)
    xu=times(lambda i:hh(2*n+1,i),[1,1,1],i)
    su=times(lambda i:hh(n+1,i),[1,2,1],i)
    xl=times(lambda i:hh(2*n,i),[1,1,1],i)
    gp=[sp.Poly(sp.expand(p),x,y) for p in gaps(i,H,elow,xu,su,xl)]
    print("unmixed n>=2 degree",i, "gap (constant, minimum nonzero coefficient)",
          [(p.TC(),min(p.coeffs())) for p in gp])

def enclosure_data(n,w):
    lx,ls=extras(n,w)
    l0=pick(hull(triangle(2*n)))
    def data(H,i):
        def prism(L,p):
            return times(lambda k:cv(3,lambda m:(1+H*m)*L(m),k),p,i)
        return (prism(lx,[1,1,1]),prism(ls,[1,2,1]),prism(l0,[1,1,1]))
    return data

# Additional lower bounds for big mixed orbits: at z=j the whole
# T_w x T_w is present. For alpha=1/2, at all integral heights in
# [alpha*j, (1-alpha)*H+alpha*j] both factors contain the integer hull
# of alpha*T_w. The interval length in lattice units is >= floor((H-1)/2).
# The formal dimension-five numerator at length zero is (1-t)h*_4
# and is still a coefficientwise lower bound for the actual h*_4.
def lowers(n,w):
    out=[lambda H,i:cv(5,lambda m:(1+m*H)*base(n,m),i)]
    if not norm(w): return out
    tri=hull(orb(w)); l=pick(tri)
    out.append(lambda H,i:cv(4,lambda m:l(m)**2,i))
    xmin,ymin=map(min,zip(*tri)); xmax,ymax=map(max,zip(*tri))
    K=hull((a,b) for a,b in product(range(xmin//2,xmax//2+1),range(ymin//2,ymax//2+1))
           if all(cross(c,d,(2*a,2*b))>=0 for c,d in zip(tri,tri[1:]+tri[:1])))
    if len(K)>2:
        ll=pick(K)
        out.append(lambda H,i:cv(5,lambda m:(1+m*((H-1)//2))*ll(m)**2,i))
    return out

# Each gap for each lower bound is affine in k when H=r+2k.
# Intersect the strict failure intervals for all lower bounds.
def missed(n,w):
    outer=enclosure_data(n,w)
    lower=lowers(n,w)
    bad=[]
    for r in (2,3):
        for i in (2,3,4):
            def gs(H):
                u,s,l=outer(H,i)
                return [gaps(i,H,f(H,i),u,s,l) for f in lower]
            g0,g1=gs(r),gs(r+2)
            for c in range(4):
                lo,hi=0,None
                for a,b in zip(g0,g1):
                    v=a[c]; slope=b[c]-v
                    if slope>0:
                        vhi=(-v-1)//slope
                        hi=vhi if hi is None else min(hi,vhi)
                    elif slope<0: lo=max(lo,v//(-slope)+1)
                    elif v>=0: hi=-1
                if hi is None or lo<=hi:
                    bad.append((i,c,r+2*lo,None if hi is None else r+2*hi))
    return bad

ws=sorted({min(orb(w)) for w in product(range(-18,19),repeat=2)
           if max(abs(w[0]),abs(w[1]),abs(w[0]-w[1]))<=18},key=lambda w:(norm(w),w))
for n in range(1,7):
    leftovers=[(w,b) for w in ws if (b:=missed(n,w))]
    print("mixed height-uniform bounds: n",n,"tested",len(ws),"inconclusive",len(leftovers),
          "max inconclusive norm",max((norm(w) for w,b in leftovers),default=None),
          "first 12",[(w,norm(w)) for w,b in leftovers[:12]],flush=True)
    if n==1:
        for w,b in leftovers[:5]:
            print("  uncovered (degree, inequality 0..3, min H, max H in parity):",w,b)
```
