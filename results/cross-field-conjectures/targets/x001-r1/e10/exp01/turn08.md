```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import math, time
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Cover the remaining anisotropy interval by Hermite interpolation *inside*
# the planted face. Start with the near-rank-one intervals certified in turn 6.
start = time.monotonic()
H = 1 << 49
P = 7
degree = 2*P-1

def sqrtbox(x):
    h = 1 << 96
    u = math.isqrt(h*h*x.numerator//x.denominator)
    return F(u,h), F(u+int(u*u*x.denominator != h*h*x.numerator),h)

def run(fs, first):
    k = len(fs)
    n = 2*k
    dirs = [(u,v) for i,j in fs for u,v in ((i,j),(-j,i))]
    rows = [(i,j,e) for i,j in fs for e in (1,-1)]
    s = (1-2*((np.arange(1<<(n-1))[:,None]>>np.arange(n))&1)).astype(np.int8)
    f = (1-2*((np.arange(1<<k)[:,None]>>np.arange(k))&1)).astype(np.int8)
    eq = (s[:,::2]==s[:,1::2])[:,None,:]
    t = np.empty((len(s),len(f),n),np.int8)
    t[:,:,::2] = np.where(eq,s[:,None,::2],f)
    t[:,:,1::2] = np.where(eq,f,s[:,None,::2])
    Z = (s[:,None,:,None]*t[:,:,None,:]).reshape(-1,n*n)
    Q = np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep = np.ones(n*n,bool)
    keep[(2*np.arange(k)+1)*(n+1)] = False
    X = (Z[:,keep]-Q[keep]/2).T.copy()
    allidx = np.arange(len(Z))
    pool = set()
    lpcounts = [0,0]
    scale = 1 << 72

    @lru_cache(None)
    def jet(z):
        low, high = [], []
        for i,j,e in rows:
            h = i*i+j*j
            for v,w in dirs:
                lo,hi = [F(0)]*P,[F(0)]*P
                for u,s,sg in ((i,j,1),(-j,i,e)):
                    x,y = u*u+z*s*s,v*v+z*w*w
                    a,b = s*s/x,w*w/y
                    sl,sh = sqrtbox(x/y)
                    g = [F(1)]
                    for l in range(1,P):
                        g.append((((a-b)/2-(l-1)*(a+b))*g[-1]
                                  -(l-2)*a*b*(g[-2] if l>=2 else 0))/l)
                    prev = F(0)
                    for l in range(P):
                        prev = ((u*v+z*s*w)*g[l]
                                +(s*w*g[l-1] if l else 0)-prev)/(1+z)
                        c = sg*prev/h
                        lo[l] += min(c*sl,c*sh)
                        hi[l] += max(c*sl,c*sh)
                low.append([math.floor(v*scale) for v in lo])
                high.append([math.ceil(v*scale) for v in hi])
        return np.array(low,dtype=object).T,np.array(high,dtype=object).T

    def control(z,h,j):
        lo,hi = jet(z)
        a,b = lo[0].copy(),hi[0].copy()
        for l in range(1,j+1):
            m = F(math.comb(j,l),math.comb(degree,l))*h**l
            a += m*(lo[l] if m>=0 else hi[l])
            b += m*(hi[l] if m>=0 else lo[l])
        return (np.array([math.floor(F(v)*H/scale) for v in a],np.int64),
                np.array([math.ceil(F(v)*H/scale) for v in b],np.int64))

    def reserve(lo,hi,needed):
        dst = ((lo+hi)/(2*H)-Q/2)[keep]
        best = -H
        for restricted in (True,False):
            if restricted and len(pool)<len(dst):
                continue
            idx = np.array(sorted(pool)) if restricted else allidx
            lpcounts[int(not restricted)] += 1
            r = linprog(np.ones(len(idx)), A_eq=X[:,idx] if restricted else X,
                        b_eq=dst,bounds=(0,None),method='highs-ds',
                        options={'time_limit':8.,'primal_feasibility_tolerance':1e-10,
                                 'dual_feasibility_tolerance':1e-10})
            if not r.success:
                continue
            nz = np.flatnonzero(r.x>0)
            ww = np.floor(H*r.x[nz]).astype(np.int64)
            if int(ww.sum())>2*H:
                continue
            ii = idx[nz]
            zz = ww@(2*Z[ii].astype(np.int64)-Q)
            err = int(np.maximum(abs(2*lo-H*Q-zz),abs(2*hi-H*Q-zz)).max())
            lower = H-int(ww.sum())-n*n*err
            pool.update(map(int,ii))
            best = max(best,lower)
            if best>needed:
                break
        return best

    def charge(l,r):
        # Cauchy bound for every entry's order-2P derivative, uniformly
        # on [l,r]. The Hermite error product is at most ((r-l)/2)^(2P).
        R = min([1+l]+[l+F(v*v,w*w) for v,w in dirs])/2
        B = F(0)
        for i,j,_ in rows[::2]:
            for v,w in dirs:
                b = F(0)
                for u,s in ((i,j),(-j,i)):
                    _,upper = sqrtbox((u*u+r*s*s)/(v*v+l*w*w))
                    b += 4*upper*(abs(u*v)+(r+R)*abs(s*w))/((i*i+j*j)*(1+l))
                B = max(B,b)
        return math.ceil(2*n*n*H*B*((r-l)/(2*R))**(2*P))

    todo = []
    left = first
    while left<1:
        right = min(2*left,F(1))
        todo.append((left,right))
        left = right
    todo.reverse()
    reached = first
    leaves = splits = 0
    worst = H
    while todo and time.monotonic()-start<258:
        l,r = todo.pop()
        assert l==reached
        need = charge(l,r)
        margin = -H
        if need<H:
            margin = H
            for z,h in ((l,r-l),(r,l-r)):
                for j in range(P):
                    lo,hi = control(z,h,j)
                    margin = min(margin,reserve(lo,hi,need)-need)
                    if margin<=0:
                        break
                if margin<=0:
                    break
        if margin<=0:
            if r-l<F(1,2**24):
                print("uncertified cell",k,l,r,"signed reserve",margin,flush=True)
                break
            mid = (l+r)/2
            todo.extend(((mid,r),(l,mid)))
            splits += 1
        else:
            reached = r
            leaves += 1
            worst = min(worst,margin)
    print("CERTIFIED z=(b/a)^2 interval",first,reached,"frames",fs,
          "Hermite degree",degree,"cells",leaves,"bisections",splits,
          "minimum reserve minus error charge",worst,"/2^49",
          "restricted/full LP calls",lpcounts,flush=True)

for fs,d in [
    ([(143,24),(55,48),(5,12)],1024),
    ([(55,48),(21,20),(20,21),(48,55)],32),
    ([(12,5),(4,3),(21,20),(5,12)],128),
    ([(15,8),(3,2),(4,3),(20,21),(3,4)],64),
]:
    if time.monotonic()-start>258:
        break
    run(fs,F(1,d))
```
