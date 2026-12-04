```python
from fractions import Fraction
from itertools import product
from math import gcd
import numpy as np
from sympy import Matrix, integer_nthroot

def cap(m):
    return int(integer_nthroot(108*m//19, 3)[0])

def rho(x,m):
    r = x % m
    return np.minimum(r,m-r)

def canonical(m,a,b):
    w = (1,a,b)
    pairs = []
    for i,c in enumerate(w):
        if gcd(c,m)==1:
            inv = pow(c,-1,m)
            pairs.append(tuple(sorted(min(v*inv%m,-v*inv%m)
                                      for k,v in enumerate(w) if k!=i)))
    return (m,*min(pairs))

def equality_seeds(m):
    D,E = cap(m),cap(m*m)
    h = m//2
    cut = (3*m+E-1)//E
    if cut>D:
        return
    pos = np.arange(m,dtype=np.int32)
    y = np.arange(1,D+1,dtype=np.int32)
    j = np.arange(1,min(h,E)+1,dtype=np.int32)
    for a in range(h+1):
        p = min(m,int((y+rho(a*y,m)).min()))
        if p<cut:
            continue
        T = np.minimum(D+1,rho(pos,m))
        np.minimum.at(T,a*y%m,y)
        np.minimum.at(T,-a*y%m,y)
        T = np.minimum(np.minimum.accumulate(T-pos)+pos,
                       np.minimum.accumulate((T+pos)[::-1])[::-1]-pos)
        b = np.arange(a,h+1,dtype=np.int32)
        d = np.minimum(p,1+T[b])
        for z in range(2,D+1):
            keep = d>=cut
            b,d = b[keep],d[keep]
            if not len(b):
                break
            d = np.minimum(d,z+T[z*b%m])
        keep = d>=cut
        b,d = b[keep],d[keep]
        if len(b):
            e = np.minimum(m,(j+rho(a*j,m)+rho(b[:,None]*j,m)).min(axis=1))
            for i in np.flatnonzero(d*e==3*m):
                yield canonical(m,a,int(b[i]))

mods = [38,190,312,518,635,645,784,1098,1729,1764,2002,2616,2648,
        3302,3354,3591,3627,3681,3708,3780]
seeds = {s for m in mods for s in equality_seeds(m)}
print("inequivalent equality seeds",len(seeds),flush=True)
seeds.update(canonical(*s) for s in [(92,35,41),(744,73,129),(2134,439,925),
                                     (2696,1140,1220),(3332,361,1199)])

def cof(B):
    return np.cross(B[..., [1,2,0],:],B[..., [2,0,1],:])

def coeffs(bounds):
    for c in product(*(range(-int(h),int(h)+1) for h in bounds)):
        if c>(0,0,0) and gcd(*c)==1:
            yield c

def lengths(B,c):
    return np.abs(np.einsum("i,nij->nj",c,B)).sum(axis=1)

def exact_min(B,C,m,u):
    # x=cB implies |c_i| <= ||x||_1 max_j |C_ij| / |det B|.
    hs = u*np.abs(C).max(axis=1)//m
    return min([int(u)]+[int(np.abs(c@B).sum()) for c in coeffs(hs)])

def xgcd(a,b):
    if b==0:
        return abs(a), (1 if a>=0 else -1), 0
    g,s,t = xgcd(b,a%b)
    return g,t,s-(a//b)*t

def chart(B,C,m):
    # A Bezout combination of the cofactor rows gives a check (1,a,b).
    w = [0,0,0]
    for v in C.tolist():
        g,s,t = xgcd(w[0],v[0])
        w = [s*x+t*y for x,y in zip(w,v)]
    assert w[0]==1 and all(int(t)%m==0 for t in (B@np.array([x%m for x in w])))
    return w[1]%m,w[2]%m

def cert(m,a,b,d,e):
    def ctr(x):
        return (x+m//2)%m-m//2
    p = [(ctr(-a*y-b*z),y,z) for z in range(-d,d+1)
         for y in range(abs(z)-d,d-abs(z)+1) if y or z]
    p.append((m,0,0))
    u = min((sum(map(abs,v)),v) for v in p)
    # A j beyond e cannot beat the witness: its centered first coordinate exceeds e.
    q = [(m,(m,0,0),0)]
    for j in range(1,min(e,m//2)+1):
        v = (j,ctr(a*j),ctr(b*j))
        q.append((sum(map(abs,v)),v,j))
    assert u[0]==d and min(q)[0]==e
    print("CERT",(m,a,b,d,e),"ratio",Fraction(d*e,m),"primal",u,
          "scaled dual",min(q),flush=True)

pert = np.array(list(product((-1,0,1),repeat=9)),dtype=np.int64).reshape(-1,3,3)
pert = pert[np.any(pert!=0,axis=(1,2))]
small = list(coeffs((2,2,2)))
ntest = nnear = neq = 0
best = None
for m0,a0,b0 in sorted(seeds):
    B0 = np.array(Matrix([[m0,0,0],[-a0,1,0],[-b0,0,1]]).lll().tolist(),
                  dtype=np.int64)
    C0 = cof(B0)
    cs = sorted(small,key=lambda c:int(np.abs(c@B0).sum()))[:12]
    ks = sorted(small,key=lambda c:int(np.abs(c@C0).sum()))[:12]
    for scale in (1,2,3,4,6,9,16):
        B = scale*B0+pert
        C = cof(B)
        m = np.abs((B[:,0,:]*C[:,0,:]).sum(axis=1))
        ok = (m>=2) & (np.gcd.reduce(np.abs(C[:,:,0]),axis=1)==1)
        B,C,m = B[ok],C[ok],m[ok]
        ntest += len(m)
        if not len(m):
            continue
        u,w = lengths(B,cs[0]), lengths(C,ks[0])
        for i in range(1,12):
            u = np.minimum(u,lengths(B,cs[i]))
            w = np.minimum(w,lengths(C,ks[i]))
            if i in (3,7,11):
                keep = 1000*u*w >= 2999*m
                B,C,m,u,w = B[keep],C[keep],m[keep],u[keep],w[keep]
                if not len(m):
                    break
        for bi,ci,mi,ui,wi in zip(B,C,m,u,w):
            mi = int(mi)
            d = exact_min(bi,ci,mi,int(ui))
            e = exact_min(ci,bi,mi,int(wi))
            q = Fraction(d*e,mi)
            if q>3:
                a,b = chart(bi,ci,mi)
                cert(mi,a,b,d,e)
                raise SystemExit
            if q==3:
                neq += 1
            elif 1000*q>=2999:
                nnear += 1
                if best is None or q>best[0]:
                    a,b = chart(bi,ci,mi)
                    best = (q,(mi,a,b,d,e),(m0,a0,b0,scale))
print("cyclic perturbation trials (not deduplicated)",ntest,"equal",neq,
      "strictly between 2999/1000 inclusive and 3",nnear,"above 3",0,
      "best strictly below in band",best,flush=True)
if best:
    cert(*best[1])
```
