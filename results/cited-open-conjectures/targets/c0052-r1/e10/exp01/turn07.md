```python
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, gcd

# Can a single large insertion force the curvature sign regardless of
# the preceding composition or its length? Certify each input monomial
# separately, uniformly in its unbounded x-exponent.
D, H = 9, 512  # anchor degree 1,...,D; inserted multiplicity 2h+eps

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def primitive(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g else tuple(v)

@lru_cache(None)
def basis(d):
    return tuple(tuple(sum((-1)**(j-k)*B(j,k)*B(d-j,z-k) for k in range(j+1))
                       for z in range(d+1)) for j in range(d+1))

def cur(a,b):
    return tuple(4*(((k+1)*(k+2)*a[k+2] if k+2<len(a) else 0)
                    -(k+b)**2*x) for k,x in enumerate(a))

def value(a,s):
    m,n=s.numerator,s.denominator
    x,g=a[-1],1
    for v in a[-2::-1]:
        g*=n; x=m*x+g*v
    return x

@lru_cache(None)
def roots(d,b):
    row=[B(2*(d+b),2*j+b) for j in range(d+1)]
    a=[sum(w*x for w,x in zip(row,col)) for col in zip(*basis(d))]
    assert cur(a,b)==tuple(-4*(d+b)**2*x for x in a)
    grid=[Q(j,512) for j in range(-512,513)]
    vals=[value(a,s) for s in grid]
    cuts=[l if x==0 else (l+r)/2 for l,r,x,y in
          zip(grid,grid[1:],vals,vals[1:]) if x==0 or x*y<0]
    assert len(cuts)==d
    return cuts

@lru_cache(None)
def mesh(d,b):
    a,k=roots(d,b),roots(d+1,b)
    pts=[Q(-1)]
    for j in range(d):
        assert k[j]<a[j]<k[j+1]
        pts.extend(((k[j]+a[j])/2,(a[j]+k[j+1])/2))
    return pts+[Q(1)]

@lru_cache(None)
def functionals(d,b):
    # Positive oriented evaluations of A (the anchor), or of K and -C
    # (the preceding row and minus its curvature with common factors removed).
    ops=[]
    bas=basis(d)
    if d<=D:
        for j,s in enumerate(mesh(d,b)[1:-1],1):
            ops.append(('A',j,primitive([(-1)**(d+j//2)*value(v,s) for v in bas])))
    if d>=2:
        for j,s in enumerate(mesh(d-1,b)):
            orient=(-1)**(d+(j+1)//2)
            ops.append(('K',j,primitive([orient*value(v,s) for v in bas])))
            ops.append(('C',j,primitive([-orient*value(cur(v,b),s) for v in bas])))
    return ops

def coefficient_parts(d,B0,C0,eps,h):
    # Input x^a y^B0 z^C0. Output exponents y,z have fixed sum L.
    # u is the number of x-splits. The positive factor
    # binom(a+r-u,u)/(a+r-u) is common to the whole output row.
    # What remains is (a-amin)*E0 + Ebase, affine in the unknown a.
    b=(B0+eps)%2; L=2*(d+b); S=B0+C0
    u=(L-S)//2; r=2*h+eps
    amin=int(S==0)  # includes the actual empty-prefix enumerator F=x
    E0=[]; Ebase=[]
    for j in range(d+1):
        y=2*j+b; z=L-y
        ny=(B0+r+y)//2; nz=(C0+r+z)//2
        V,v=B(ny,y),B(ny-1,y)
        W,w=B(nz,z),B(nz-1,z)
        e0=V*W-v*w
        e1=v*W+V*w+2*v*w
        E0.append(e0)
        Ebase.append((amin+r-u)*e0-u*e1)
    return E0,Ebase

def test_case(d,B0,C0,eps):
    b=(B0+eps)%2; L=2*(d+b)
    # E0 has degree <= L-1 (top terms cancel); Ebase degree <= L.
    seq=[coefficient_parts(d,B0,C0,eps,h) for h in range(H,H+L+2)]
    ops=functionals(d,b)
    nz=0
    for part in (0,1):
        diffs=[z[part] for z in seq]
        for k in range(L+2):
            v=diffs[0]
            if any(v):
                for name,j,f in ops:
                    x=sum(u*w for u,w in zip(v,f))
                    if x<0 or (k==0 and x==0) or (k>L and x!=0):
                        print("mesh certificate failed at",dict(d=d,B0=B0,C0=C0,
                              eps=eps,part=part,order=k,functional=name,point=j,H=H),
                              "not a reachable curvature witness",flush=True)
                        return None
                    nz+=int(x>0)
            else:
                assert k>0
            diffs=[[y-x for x,y in zip(a,b)] for a,b in zip(diffs,diffs[1:])]
    return 2*len(ops),nz

def run():
    totals=[0,0,0]
    for d in range(1,D+2):
        ct=polys=pos=0
        for eps in (0,1):
            for S in range(0,2*(d+1)+1,2):
                for B0 in range(S+1):
                    C0=S-B0
                    L=2*(d+(B0+eps)%2)
                    if S>L: continue
                    a=test_case(d,B0,C0,eps)
                    if a is None: return
                    ct+=1; polys+=a[0]; pos+=a[1]
        totals=[x+y for x,y in zip(totals,(ct,polys,pos))]
        print("output row degree",d,"input types, signed polynomials, positive differences",
              ct,polys,pos,flush=True)
    print("ALL PREFIXES, all r >=",2*H,"anchor degrees 1 through",D,"totals",totals)
    print("d=2 beta=0 rational mesh",mesh(2,0))
run()
```
