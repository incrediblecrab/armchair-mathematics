```python
from math import comb, isqrt, lcm
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Relax *all* cubics to bivariate means, with groups chosen by the signs
# of the partials. Pad irrelevant inputs to 12. Coefficients below are
# in quarter units. No five- or six-bit classification is used.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,j,u):
    return sum((-1)**i*C(u,i)*C(n-u,j-i) for i in range(u+1))
def minnorm(z,s):
    if not s:
        return np.where(z==0,0,10000)
    q,r = np.divmod(abs(z),s)
    return s*q*q+(2*q+1)*r

@lru_cache(None)
def edge(n,plus,minus):
    out = []
    even,odd = (plus+minus)//2,(plus-minus)//2
    for a in range(-4,5):
        for b in range(-isqrt(16*n),isqrt(16*n)+1):
            p = (a,b,even-a,odd-b)
            if any(p[k] and k>n for k in range(4)): continue
            if sum(int(minnorm(z,C(n,k))) for k,z in enumerate(p))>16: continue
            for j in range(n+1):
                t = sum(z*K(n,j,k) for k,z in enumerate(p) if z)
                if abs(t)>4*C(n,j) or (t-4*C(n,j))%8: break
            else:
                out.append(p)
    return out

@lru_cache(None)
def opp(n,pp,mp,pm,mm):
    # The correction to the corner interpolant on these two edges is
    # (x^2-1)(a+b*y+t*x); the coefficient t must agree on y=+-1.
    out = []
    for u in edge(n,pp,mp):
        for v in edge(n,pm,mm):
            if u[3]!=v[3] or (u[2]-v[2])%2: continue
            out.append(((u[2]+v[2])//2,(u[2]-v[2])//2,u[3],max(abs(u[1]),abs(v[1]))))
    return np.array(out,dtype=np.int32).reshape(-1,4)

powers = [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]
relax = {}
validrows = 0
for n in range(6,13):
    k = 12-n
    orbits = [C(n,i)*C(k,j) for i,j in powers]
    layers = [(i,j) for i in range(n+1) for j in range(k+1)]
    cap = np.array([4*C(n,i)*C(k,j) for i,j in layers],dtype=np.int32)
    T = np.array([[K(n,i,r)*K(k,j,s) if r<=n and s<=k else 0 for i,j in layers]
                  for r,s in powers],dtype=np.int32)
    for mp,pm,mm in product((-4,4),repeat=3):
        pp = 4
        U,V = opp(n,pp,mp,pm,mm),opp(k,pp,pm,mp,mm)
        if not len(U) or not len(V): continue
        v0,v1,v2,vlim = V.T
        c00,c10,c01,c11 = [(pp+i*mp+j*pm+i*j*mm)//4 for i,j in
                             [(1,1),(-1,1),(1,-1),(-1,-1)]]
        for u0,u1,u2,ulim in U:
            z = np.empty((len(V),10),dtype=np.int32)
            z[:,0],z[:,1],z[:,2] = c00-u0-v0,c10-u2-v1,c01-u1-v2
            z[:,3],z[:,4],z[:,5] = u0,c11,v0
            z[:,6],z[:,7],z[:,8],z[:,9] = u2,u1,v1,v2
            keep = sum(minnorm(x,s) for x,s in zip(z.T,orbits)) <= 16
            z,vl = z[keep],vlim[keep]
            tab = z@T
            keep = ((abs(tab)<=cap)&((tab-cap)%8==0)).all(axis=1)
            z,vl = z[keep],vl[keep]
            validrows += len(z)
            if not len(z): continue
            a,b,c,d,e,f,g,h,i,j = z.T
            forms = np.stack((a,b+c,d+e+f,g+h+i+j,b-c,2*d-2*f,3*g+h-i-3*j),axis=1)
            # Extra column records whether the logged |linear level| <= 3/2
            # bound holds for this table (all orientations) and its four edges.
            limits = np.maximum(np.maximum(ulim,vl),abs(b)+abs(c))
            for row,lim in zip(forms,limits):
                key = tuple(map(int,row))
                relax[key] = min(relax.get(key,100),int(lim))
print("feasible aggregated rows, distinct (4G,4H), means:",
      validrows,len(relax),len({x[:4] for x in relax}),flush=True)

def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j] += x*y
    return tuple(r)
@lru_cache(None)
def R3(g):
    r = [-x for x in mul(g,g)]
    r[0] += 16
    for i in range(2,len(r)): r[i] += r[i-2]
    assert r[-2:]==[0,0]
    return mul(mul(r[:-2],r[:-2]),r[:-2])
@lru_cache(None)
def H4(h):
    p = mul(h,h)
    return mul(p,p)+(0,)*4
N = 12
common = lcm(*(comb(N,k) for k in range(N+1)))
weights = [[common//comb(N,i)*comb(k,i) for i in range(k+1)] for k in range(N+1)]
def certify(b,z=0):
    if min(b)>=0: return True
    if b[0]<0 or b[-1]<0 or z==12: return False
    l,r = [],[]
    for k in range(N+1):
        l.append(b[0]<<(N-k)); r.append(b[-1]<<(N-k))
        b = [x+y for x,y in zip(b,b[1:])]
    return certify(l,z+1) and certify(r[::-1],z+1)
@lru_cache(None)
def test(r,h):
    c = [9*a-16*b for a,b in zip(r,h)]
    for s in (-1,1):
        t = [a*s**i for i,a in enumerate(c)]
        if not certify([sum(x*y for x,y in zip(w,t)) for w in weights]): return False
    return True
bad = [x for x in relax if not test(R3(x[:4]),H4(x[4:]))]
print("failed universal cubic single-step bound by minimum linear cap:",Counter(relax[x] for x in bad))
bad6 = [x for x in bad if relax[x]<=6]
print("bad even with 3/2 bound:",len(bad6),"distinct means:",len({x[:4] for x in bad6}))
print("first ten:",sorted(bad6)[:10])
```

