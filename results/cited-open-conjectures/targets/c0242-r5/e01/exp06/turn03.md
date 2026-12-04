```python
from itertools import combinations
from math import comb, prod
from time import monotonic
import numpy as np

# For each gap pattern, sieve a million even starting radii at once.
# q=a/2, t=4q+1, x=m-a.  For any prime p a simultaneous zero requires
# P(x,t)=P(x-1,t)=0 mod p, even when some weight factors vanish mod p.
Q = 1_000_000
primes = (151,157,163,167,173,179,181,191,193,197,199,211,223,227)
start = monotonic()
signs = (1,-1,-1,1,1)

def table(p,w):
    x = np.arange(p,dtype=np.int32)
    z = (x[None,:] + 4*x[:,None] + 1) % p
    fall = [np.ones(p,dtype=np.int32)]
    for j in range(w):
        fall.append(fall[-1]*(x-j) % p)
    W = [None]*(w+1)
    suf = np.ones_like(z)
    for j in range(w,-1,-1):
        W[j] = (suf*fall[j] % p).astype(np.int16)
        if j:
            suf = suf*(z+j-1) % p
    return (p,W,W[0]+W[w])

def residue_mask(tab,b,c,d):
    p,W,ends = tab
    v = ends - W[b] - W[c] + W[d]
    zero = (v == 0) | (v == p) | (v == -p) | (v == 2*p)
    return (zero[:,1:] & zero[:,:-1]).any(axis=1) | (zero[:,0] & zero[:,-1])

def weights(x,t,J):
    w = J[-1]
    return [prod(range(x-j+1,x+1))*prod(range(x+t+j,x+t+w)) for j in J]

def crossing(q,J):
    a = 2*q
    r = tuple(a+j for j in J)
    t = 2*a+1
    co = tuple(s*(i*i-a*a) for s,i in zip(signs,r))
    def h(m):
        return sum(k*v for k,v in zip(co,weights(m-a,t,J)))
    lo = max(4097,r[-1])
    hi = r[-1]*(r[-1]-1)-a*a
    if hi < lo or h(lo) > 0:
        return 0,0
    while lo < hi:
        mid = (lo+hi)//2
        if h(mid) >= 0:
            hi = mid
        else:
            lo = mid+1
    W = weights(lo-a,t,J)
    if sum(k*v for k,v in zip(co,W)):
        return 0,0
    A = sum(s*v for s,v in zip(signs,W))
    T = sum(s*i*i*v for s,i,v in zip(signs,r,W))
    assert T == a*a*A
    if A:
        return 1,0
    # The four centered moments, after dividing by the same nonzero
    # rational common factor, are A,0,T,0.
    print("CERTIFICATE:",dict(n=2*lo,radii=r,scaled_binomials=W,
                              centered_moments=(A,0,T,0)),flush=True)
    return 1,1

def search():
    total = slow = hzero = both = 0
    for w in range(18,65,2):
        tabs = [table(p,w) for p in primes]
        nw = sw = hw = bw = 0
        for b,c in combinations(range(1,w,2),2):
            for d in range(c+1,w,2):
                if monotonic()-start > 267:
                    print("STOP before gaps", (0,b,c,d,w),
                          "completed patterns in this span",nw,
                          "total completed patterns",total+nw,
                          "tuples",(total+nw)*Q,"exact bisection inputs",slow+sw,
                          "H zeros among sieve survivors",hzero+hw,"hits",both+bw,flush=True)
                    return
                J = (0,b,c,d,w)
                qs = None
                for tab in tabs:
                    p = tab[0]
                    mask = residue_mask(tab,b,c,d)
                    if qs is None:
                        residues = np.flatnonzero(mask).astype(np.int32)
                        qs = (np.arange(0,Q+1,p,dtype=np.int32)[:,None]
                              + residues[None,:]).ravel()
                        qs = qs[(qs>=1) & (qs<=Q)]
                    else:
                        qs = qs[mask[qs % p]]
                    if len(qs) <= 3:
                        break
                sw += len(qs)
                for q in qs:
                    h,k = crossing(int(q),J)
                    hw += h
                    bw += k
                nw += 1
        assert nw == comb(w//2,3)
        total += nw
        slow += sw
        hzero += hw
        both += bw
        print("span",w,"patterns",nw,"post-sieve tuples",sw,
              "post-sieve H zeros",hw,"hits",bw,
              "cumulative tuples",total*Q,"seconds",round(monotonic()-start,1),flush=True)
    print("TOTAL",total*Q,slow,hzero,both)

search()
```
