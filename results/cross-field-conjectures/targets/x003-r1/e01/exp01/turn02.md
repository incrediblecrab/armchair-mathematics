```python
import time
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import integer_nthroot

def cap(det):
    return int(integer_nthroot(108 * det // 19, 3)[0])

def rho(t, m):
    r = t % m
    return np.minimum(r, m-r)

def scan(m, num=59, den=20):
    D, E = cap(m), cap(m*m)
    cutoff = (num*m + den*E-1)//(den*E)
    if cutoff > D:
        return []
    h = m//2
    pos = np.arange(m, dtype=np.int16)
    aa = np.arange(h+1, dtype=np.int32)
    y = np.arange(1,D+1,dtype=np.int32)
    plane = np.minimum(m, (rho(aa[:,None]*y,m)+y).min(axis=1))
    aa = aa[plane >= cutoff]
    out = []
    for start in range(0,len(aa),64):
        a = aa[start:start+64]
        u = np.arange(len(a))
        # T[i,t] is the truncated shortest |x|+|y| with x+a[i]*y=t mod m.
        T = np.tile(np.minimum(D+1, rho(pos,m)), (len(a),1))
        for k in range(D,0,-1):
            t = a*k % m
            T[u,t] = np.minimum(T[u,t],k)
            T[u,-t] = np.minimum(T[u,-t],k)
        left = np.minimum.accumulate(T-pos,axis=1)+pos
        right = np.minimum.accumulate((T+pos)[:,::-1],axis=1)[:,::-1]-pos
        T = np.minimum(left,right)
        # Any path wrapping across residue zero is dominated by the seed at zero.
        u,b = np.nonzero((T[:,:h+1]+1 >= cutoff) & (pos[:h+1] >= a[:,None]))
        d = np.minimum(plane[a[u]],T[u,b]+1)
        for z in range(2,D+1):
            if not len(b):
                break
            d = np.minimum(d, z+T[u,z*b % m])
            keep = d >= cutoff
            u,b,d = u[keep],b[keep],d[keep]
        assert np.all(d<=D)
        j = np.arange(1,min(h,E)+1,dtype=np.int32)
        for k in range(0,len(b),256):
            c,bk,dk = a[u[k:k+256]],b[k:k+256],d[k:k+256]
            e = np.minimum(m,(j + rho(c[:,None]*j,m) + rho(bk[:,None]*j,m)).min(axis=1))
            for i in np.flatnonzero(den*dk*e >= num*m):
                out.append((m,int(c[i]),int(bk[i]),int(dk[i]),int(e[i])))
    return out

def cert(rec):
    m,a,b,d,e = rec
    P = [(x,y,z) for z in range(-d,d+1)
         for y in range(abs(z)-d,d-abs(z)+1)
         for x in range(abs(z)+abs(y)-d,d-abs(z)-abs(y)+1)
         if (x or y or z) and (x+a*y+b*z)%m == 0]
    assert P and min(sum(map(abs,v)) for v in P)==d
    jnorm = [sum(min(t*j%m,(-t*j)%m) for t in (1,a,b)) for j in range(1,m//2+1)]
    assert min([m]+jnorm)==e
    print("CERT",rec,"ratio",Fraction(d*e,m),"primal contacts",P,
          "dual minimizing j",[j+1 for j,t in enumerate(jnorm) if t==e],flush=True)

t0 = time.monotonic()
counts = Counter()
bestbelow = []
equalmods = set()
allwins = []
for m in range(2,4001):
    for rec in scan(m):
        _,a,b,d,e = rec
        q = Fraction(d*e,m)
        if q > 3:
            allwins.append(rec)
        elif q == 3:
            counts["equal"] += 1
            equalmods.add(m)
        else:
            counts["near"] += 1
            bestbelow.append((q,rec))
    if allwins:
        for rec in allwins[:3]:
            cert(rec)
        break
    if m%250==0 or time.monotonic()-t0>235:
        bestbelow = sorted(bestbelow,reverse=True)[:20]
        print("all moduli 2 through",m,"signed/swap representatives; counts >=59/20",
              dict(counts),"equality moduli",sorted(equalmods),
              "best strict near miss",bestbelow[:1],"seconds",int(time.monotonic()-t0),flush=True)
    if time.monotonic()-t0>235:
        break
if bestbelow:
    cert(max(bestbelow)[1])
```
