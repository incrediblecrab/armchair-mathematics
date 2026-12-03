```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, isqrt, lcm, floor
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import minimize_scalar

# Find the sharp constant of the cubic relaxation from turn 6, and the
# sharp constant for actual quadratics. Floating point selects a narrow
# interval; neither endpoint nor the identification of the optimum relies on it.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,j,u):
    return sum((-1)**i*C(u,i)*C(n-u,j-i) for i in range(u+1))
def minnorm(z,s):
    if not s: return np.where(z==0,0,10000)
    q,r = np.divmod(abs(z),s)
    return s*q*q+(2*q+1)*r
@lru_cache(None)
def edge(n,p,m):
    out = []
    for a in range(-4,5):
        for b in range(-isqrt(16*n),isqrt(16*n)+1):
            t = (a,b,(p+m)//2-a,(p-m)//2-b)
            if any(z and i>n for i,z in enumerate(t)): continue
            if sum(int(minnorm(z,C(n,i))) for i,z in enumerate(t))>16: continue
            for j in range(n+1):
                y = sum(z*K(n,j,i) for i,z in enumerate(t) if z)
                if abs(y)>4*C(n,j) or (y-4*C(n,j))%8: break
            else: out.append(t)
    return out
@lru_cache(None)
def opp(n,pp,mp,pm,mm):
    return np.array([((u[2]+v[2])//2,(u[2]-v[2])//2,u[3])
        for u in edge(n,pp,mp) for v in edge(n,pm,mm)
        if u[3]==v[3] and (u[2]-v[2])%2==0],dtype=np.int32).reshape(-1,3)
def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j] += x*y
    return tuple(r)
def reflect(p,s):
    return tuple(s**i*a for i,a in enumerate(p))
def add(curves,g,h,example):
    r = [-x for x in mul(g,g)]
    r[0] += 16
    for i in range(2,len(r)): r[i] += r[i-2]
    assert r[-2:]==[0,0]
    r = tuple(r[:-2])
    if not any(r):
        assert not any(h)
        return
    key = min((reflect(r,s), tuple(t*x for x in reflect(h,s)))
              for s,t in product((-1,1),repeat=2))
    curves.setdefault(key,(g,h,example))

cubic = {}
powers = [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]
for n in range(6,13):
    k = 12-n
    orbits = [C(n,i)*C(k,j) for i,j in powers]
    layers = list(product(range(n+1),range(k+1)))
    cap = np.array([4*C(n,i)*C(k,j) for i,j in layers],dtype=np.int32)
    T = np.array([[K(n,i,r)*K(k,j,s) if r<=n and s<=k else 0 for i,j in layers]
                  for r,s in powers],dtype=np.int32)
    for mp,pm,mm in product((-4,4),repeat=3):
        pp = 4
        U,V = opp(n,pp,mp,pm,mm),opp(k,pp,pm,mp,mm)
        if not len(U) or not len(V): continue
        v0,v1,v2 = V.T
        c00,c10,c01,c11 = [(pp+i*mp+j*pm+i*j*mm)//4 for i,j in
                             [(1,1),(-1,1),(1,-1),(-1,-1)]]
        for u0,u1,u2 in U:
            z = np.empty((len(V),10),dtype=np.int32)
            z[:,0],z[:,1],z[:,2] = c00-u0-v0,c10-u2-v1,c01-u1-v2
            z[:,3],z[:,4],z[:,5] = u0,c11,v0
            z[:,6],z[:,7],z[:,8],z[:,9] = u2,u1,v1,v2
            z = z[sum(minnorm(x,s) for x,s in zip(z.T,orbits))<=16]
            tab = z@T
            z = z[((abs(tab)<=cap)&((tab-cap)%8==0)).all(axis=1)]
            for row in z:
                a,b,c,d,e,f,g,h,i,j = map(int,row)
                add(cubic,(a,b+c,d+e+f,g+h+i+j),(b-c,2*d-2*f,3*g+h-i-3*j),
                    (n,tuple(map(int,row))))

quad = {}
W = np.array([[(-1)**((u&x).bit_count()) for u in range(16)] for x in range(16)],dtype=np.int16)
bits = (np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1
v = (2*bits-1).astype(np.int16)@W
good = ((v[:,[7,11,13,14,15]]==0).all(1)&
        (v[:,[3,5,6,9,10,12]]!=0).any(1))
for word in np.flatnonzero(good):
    vals = list(map(int,v[word]))
    assert all(x%4==0 for x in vals)
    g = tuple(sum(x//4 for u,x in enumerate(vals) if u.bit_count()==k) for k in range(4))
    for mask in range(16):
        h = tuple(sum((u.bit_count()-2*(u&mask).bit_count())*(x//4)
                      for u,x in enumerate(vals) if u.bit_count()==k) for k in range(1,4))
        add(quad,g,h,(int(word),mask))

N = 12
common = lcm(*(comb(N,k) for k in range(N+1)))
weights = [[common//comb(N,i)*comb(k,i) for i in range(k+1)] for k in range(N+1)]
def certify(b,z=0):
    if min(b)>=0: return True
    if b[0]<0 or b[-1]<0 or z==22: return False
    l,r = [],[]
    for k in range(N+1):
        l.append(b[0]<<(N-k)); r.append(b[-1]<<(N-k))
        b = [x+y for x,y in zip(b,b[1:])]
    return certify(l,z+1) and certify(r[::-1],z+1)
def upper_cert(r,h,d,K):
    r3 = mul(mul(r,r),r)
    h2 = mul(h,h)
    h4 = mul(h2,h2)+(0,)*4
    c = [K.numerator*d*d*a-16*K.denominator*b for a,b in zip(r3,h4)]
    return all(certify([sum(x*y for x,y in zip(w,reflect(c,s))) for w in weights])
               for s in (-1,1))
def ev(p,x):
    v = 0
    for a in reversed(p): v = v*x+a
    return v

x,y = sp.symbols("x y")
def opt(name,curves,d):
    grid = np.linspace(-1,1,4097)
    best = (-1,None,None)
    for r,h in curves:
        rr,hh = ev(r,grid),ev(h,grid)
        z = np.divide(16*hh**4,d*d*rr**3,out=np.zeros_like(grid),where=rr>1.e-8)
        i = int(z.argmax())
        def value(t):
            R = ev(r,t)
            return 16*ev(h,t)**4/(d*d*R**3) if R>1.e-8 else 0.
        a = minimize_scalar(lambda t:-value(t),method="bounded",
                            bounds=(grid[max(0,i-1)],grid[min(i+1,4096)]),
                            options={"xatol":1.e-14})
        q = grid[i] if z[i]>=-a.fun else a.x
        if value(q)>best[0]: best = value(q),(r,h),q
    _,winner,t = best
    point = F(round(t*10**10),10**10)
    r,h = winner
    assert ev(r,point)>0
    exact = 16*ev(h,point)**4/(d*d*ev(r,point)**3)
    den = 10**8
    L = F(floor(exact*den)-1,den)
    U = L+F(3,den)
    assert exact>L and all(upper_cert(r,h,d,U) for r,h in curves)
    finalists = [key for key in curves if not upper_cert(*key,d,L)]
    facs = set()
    for r,h in finalists:
        rr,hh = ev(r,x),ev(h,x)
        if hh==0: continue
        p,q = sp.fraction(sp.cancel(16*hh**4/(d*d*rr**3)))
        crit = sp.diff(p,x)*q-p*sp.diff(q,x)
        values = [p.subs(x,t)-y*q.subs(x,t) for t in (-1,1)]
        if crit==0:
            values += [p.subs(x,0)-y*q.subs(x,0)]
        else:
            assert sp.resultant(p,q,x)!=0
            values += [sp.resultant(p-y*q,crit,x)]
        for eq in values:
            assert eq!=0
            for ff,k in sp.factor_list(eq)[1]:
                poly = sp.Poly(ff,y)
                if poly.degree()>0 and poly.count_roots(sp.Rational(L),sp.Rational(U)):
                    facs.add(poly.monic().clear_denoms(convert=True)[1].as_expr())
    print(name,"curves, finalists:",len(curves),len(finalists))
    print("rigorous optimum fourth-power interval:",str(L),str(U))
    print("only possible minimal polynomial(s) in this interval:",sorted(map(str,facs)))
    assert len(facs)==1 and sp.Poly(next(iter(facs)),y).count_roots(sp.Rational(L),sp.Rational(U))==1
    print("fourth power ~",float(exact),"lambda ~",float(exact)**0.25)
    print("lower witness: canonical (R,4H), rational point; original 4G,4H and source:",
          winner,str(point),curves[winner])
opt("quadratic gates",quad,2)
opt("cubic relaxation",cubic,3)
```
