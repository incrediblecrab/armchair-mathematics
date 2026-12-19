```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
from fractions import Fraction as F
import numpy as np

L, c = 10000, F(4, 9)
seeds = [
    (11,8875137397398728,[5,101,2,3,107,3,1,113,2,5,7],924,7,410),
    (10,12608878368396,[101,3,2,107,1,6,8,113,6,8],906,7,347),
    (10,28548622101248,[5,101,1,1,5,107,5,2,113,7],800,7,445),
    (10,8783055410848,[2,7,8,3,101,107,2,1,8,113],810,5,209),
    (13,37197719747015798393920,[5,1,14,5,1,3,37,8,2,6,3,59,4],7409,107,404),
    (14,473726832595123519279832264,[5,1,5,14,2,6,4,8,8,6,37,59,1,5],12257,103,389),
    (13,112769092059397035105480,[1,3,7,3,14,1,4,4,7,2,37,4,59],5575,116,439),
    (10,6590421064352,[5,14,4,3,37,5,6,4,1,59],756,79,304),
]

def decode(k, code):
    A = np.zeros((k,k), dtype=np.int64)
    for j in range(k):
        for i in range(j):
            A[i,j] = A[j,i] = (code >> (j*(j-1)//2+i)) & 1
    return A

def masks_for(A):
    k = len(A)
    masks = np.arange(1 << k)
    ok = np.ones(len(masks), dtype=bool)
    nt = 0
    for i,j,h in it.combinations(range(k), 3):
        if A[i,j] and A[i,h] and A[j,h]:
            assert not np.any(A[i] & A[j] & A[h])
            nt += 1
            q = (1<<i)|(1<<j)|(1<<h)
            ok &= (masks & q) != q
    assert nt
    return masks[ok]

def gram(A,b,sign):
    w = np.sqrt(np.array(b)/sum(b))
    d,V = np.linalg.eigh(sign * A * w[:,None]*w)
    H = ((V * np.maximum(d,0)) @ V.T)/(w[:,None]*w)
    cols = []
    while H.diagonal().max() > 1e-10:
        j = np.argmax(H.diagonal().round(11))
        v = H[:,j]/np.sqrt(H[j,j])
        cols.append(v)
        H -= np.outer(v,v)
    R = np.rint(L*np.array(cols).T).astype(np.int64)
    K = (R @ R.T).astype(object)
    bb = np.outer(np.array(b,dtype=object),b)
    expr = K*(2*L**2*A-K) if sign == 1 else (L**2*A+K)**2
    return R,F(int(np.sum(bb*expr)),sum(b)**2*L**4)

def coords(R,b,bits):
    w = np.array(b)/sum(b)
    G = R/L
    S,U = np.linalg.eigh(G.T @ (w[:,None]*G))
    assert S.min() > 0
    a = (bits*w) @ G @ U
    return S,U,a

def cross_vectors(t,f,S,a):
    # Maximize Z-t-sqrt((t-f)(||y||^4+t)) separately in each row.
    gap = math.sqrt(max(0,t-f))
    lo,hi = np.zeros(len(a)),np.full(len(a),gap)
    for _ in range(38):
        h = (lo+hi)/2
        y = a/(S+h[:,None])
        v = np.sum(y*y,axis=1)
        low = h < gap*v/np.sqrt(v*v+t)
        lo,hi = np.where(low,h,lo),np.where(low,hi,h)
    y = a/(S+((lo+hi)/2)[:,None])
    v = np.sum(y*y,axis=1)
    z = np.sum(2*a*y-S*y*y,axis=1)
    return z-t-gap*np.sqrt(v*v+t),y

def lower(A,b,masks,bits,R,f):
    S,U,a = coords(R,b,bits)
    q = np.sum(a*a/S,axis=1)
    old = {sum(int(v)<<i for i,v in enumerate(row)) for row in A}
    novel = np.array([int(m) not in old and m != 0 for m in masks])
    best = None
    def trial(t,eligible):
        nonlocal best
        tf,ff = float(t),float(f)
        ii = np.flatnonzero(eligible & (q >= tf+math.sqrt(max(0,tf-ff)*tf)-1e-13))
        if not len(ii):
            return False
        sc,y = cross_vectors(tf,ff,S,a[ii])
        for z in np.argsort(sc)[::-1][:12]:
            if sc[z] < -1e-12:
                break
            idx = ii[z]
            Y = np.rint(L*(U @ y[z])).astype(np.int64)
            g = [int(h) for h in R @ Y]
            m = int(masks[idx])
            Z = F(sum(v*(2*L**2*((m>>i)&1)*g[i]-g[i]**2)
                      for i,v in enumerate(b)),sum(b)*L**4)
            D = F(sum(int(v)**2 for v in Y)**2,L**4)
            if Z <= t or (Z-t)**2 <= (t-f)*(D+t):
                continue
            x = ((Z-f)/(Z+D)).limit_denominator(10000)
            p = (f+2*x*Z-x*x*D)/(1+x)**2
            if x <= 0 or p <= t:
                continue
            if p > c:
                print("CROSSING",len(A),A.tolist(),b,m,"R,Y,L",R.tolist(),Y.tolist(),L,
                      "f,Z,D,x,lower",f,Z,D,x,p,flush=True)
                raise SystemExit
            if best is None or p > best[0]:
                best = p,m,x
            return True
        return False

    trial(c,np.ones(len(masks),dtype=bool))
    lo,hi = f,c
    for _ in range(22):
        mid = (lo+hi)/2
        if trial(mid,novel):
            lo = max(mid,best[0])
        else:
            hi = mid
        if hi-lo < F(1,10**8):
            break
    return best

def upper_candidates(t,u,S,a,s):
    # A rational negative Gram gives the actual spectral upper bound
    # (u+2*x*V+x^2*D)/(1+x)^2. Choose its new vector to minimize
    # V-sqrt((t-u)(t-D)), with D=||v||^4 <= t.
    delta = t-u
    V0 = s - t - math.sqrt(max(0,delta)*t)
    ii = np.flatnonzero(V0 > -1e-11)
    if not len(ii):
        return ii,np.empty((0,len(S))),float(V0.max())
    a = a[ii]
    lo,hi = np.zeros(len(ii)),np.full(len(ii),4.)
    for _ in range(44):
        h = (lo+hi)/2
        y = -a/(S+h[:,None])
        v = np.sum(y*y,axis=1)
        low = h*h*(t-v*v) < delta*v*v
        lo,hi = np.where(low,h,lo),np.where(low,hi,h)
    y = -a/(S+hi[:,None])
    D = np.sum(y*y,axis=1)**2
    V = s[ii] + np.sum(2*a*y+S*y*y,axis=1)
    residual = V-t-np.sqrt(max(0,delta)*np.maximum(0,t-D))
    return ii,y,float(np.maximum(D-t,residual).max())

def exact_upper(t,u,R,b,masks,bits,ii,rows):
    # Check every mask using Python integers, including all zero-vector cases.
    B = sum(b)
    bad = []
    certs = 0
    nz = dict(zip(ii,rows))
    for j,m in enumerate(masks.tolist()):
        if j in nz:
            Y = nz[j]
            g = [int(v) for v in R @ Y]
            V = F(sum(v*(L**2*((m>>i)&1)+g[i])**2 for i,v in enumerate(b)),B*L**4)
            D = F(sum(int(v)**2 for v in Y)**2,L**4)
        else:
            V = F(sum(v for i,v in enumerate(b) if (m>>i)&1),B)
            D = F(0)
        if u <= t and D <= t and (V<=t or (V-t)**2 <= (t-u)*(t-D)):
            certs += 1
        else:
            bad.append(m)
    return certs,bad

total = passed = gains = 0
for serial,(k,code,b,m,num,den) in enumerate(seeds,1):
    extcode = code | (m << (k*(k-1)//2))
    A = decode(k+1,extcode)
    b = [v*den for v in b]+[sum(b)*num]
    d = math.gcd(*b)
    b = [v//d for v in b]
    masks = masks_for(A)
    bits = ((masks[:,None]>>np.arange(k+1))&1)
    R,f = gram(A,b,1)
    C,u = gram(A,b,-1)
    assert f <= u < c
    best = lower(A,b,masks,bits,R,f)
    if best is not None and best[0] > u:
        gains += 1
    S,U,a = coords(C,b,bits)
    s = bits @ np.array(b)/sum(b)
    # Choose the smallest working target on a 1/1000 grid, then check exactly.
    low,high = math.floor(1000*u),445
    while high-low > 1:
        j = (low+high)//2
        if upper_candidates(j/1000,float(u),S,a,s)[2] < -2e-8:
            high = j
        else:
            low = j
    t = min(c,F(high,1000))
    def certify(t):
        ii,y,_ = upper_candidates(float(t),float(u),S,a,s)
        rows = np.rint(L*(y @ U.T)).astype(np.int64)
        return exact_upper(t,u,C,b,masks,bits,ii,rows)
    ncert,bad = certify(t)
    if bad and t < c:
        t = c
        ncert,bad = certify(t)
    total += len(masks)
    passed += ncert
    print("seed",serial,"cells/code",k+1,extcode,"base integer masses",b,
          "base interval",f,u,"legal",len(masks),"uniform actual upper",t,
          "certified",ncert,"misses",bad[:15],
          "best novel (lower,mask,x)",tuple(map(str,best)) if best else None,flush=True)
print("SUMMARY: exact all-mass actual-spectrum certificates",passed,"/",total,
      "; base improvements verified above the base spectral upper",gains,"/",len(seeds))
```
