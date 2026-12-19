```python
from collections import Counter
from itertools import accumulate
from math import gcd
from time import monotonic
import numpy as np

def family(s):
    mu = tuple(v for v in range(2*s-1, 0, -2) for _ in range(2))
    lam = (2*s,) + mu[1:-1] + (0,)
    layers = []
    for i in range(1, 2*s):
        b = lam[:i]
        layers.append([(b, 1)] + [
            (b[:j]+(v-1,)+b[j+1:], 0) for j,v in enumerate(b)
            if v > (b+(0,))[j+1]])
    return lam, mu, layers+[[(lam, 0)]]

def hook(a,i,j):
    u = a[i]-j
    v = sum(w >= j for w in a[i+1:])
    return (u,v+1), (u+1,v)

def branch(a,b):
    e = Counter()
    cols = {j for u,v in zip(a+(0,),b) for j in range(u+1,v+1)}
    for i,u in enumerate(a):
        if b[i] == u:
            continue
        for j in range(1,u+1):
            if j not in cols:
                h,g = hook(a,i,j)
                H,G = hook(b,i,j)
                e.update((h,G))
                e.subtract((g,H))
    return e

def binmul(x,h):
    a,b = h
    A,B = x.shape
    y = np.zeros((A+a,B+b),dtype=object)
    y[:A,:B] = x
    y[a:,b:] -= x
    return y

def trydiv(x,h):
    a,b = h
    A,B = x.shape
    if a >= A or b >= B:
        return None
    y = x.copy()
    u,v = a,b
    while u<A and v<B:
        y[u:,v:] += y[:A-u,:B-v]
        u,v = 2*u,2*v
    if (a and y[A-a:].any()) or (b and y[:,B-b:].any()):
        return None
    return y[:A-a,:B-b].copy()

def merge(terms):
    if len(terms)==1:
        return terms[0]
    keys = set().union(*(e.keys() for e,x in terms))
    base = Counter({h:min(e[h] for e,x in terms) for h in keys})
    polys = []
    for e,x in terms:
        for h in keys:
            for _ in range(e[h]-base[h]):
                x = binmul(x,h)
        polys.append(x)
    y = np.zeros(tuple(max(x.shape[j] for x in polys) for j in (0,1)),dtype=object)
    for x in polys:
        A,B = x.shape
        y[:A,:B] += x
    ii,jj = np.nonzero(y)
    assert len(ii)
    return Counter({h:v for h,v in base.items() if v}), y[:max(ii)+1,:max(jj)+1].copy()

def ray(h):
    a,b = h
    g = gcd(a,b)
    return a//g,b//g

def raw_core(s):
    lam,mu,layers = family(s)
    dp = {((),0):(Counter(),np.array([[1]],dtype=object))}
    for layer in layers:
        nxt = {}
        for b,pb in layer:
            terms = []
            for (a,pa),(e,x) in dp.items():
                if not all(b[j]>=u>=b[j+1] for j,u in enumerate(a)):
                    continue
                f = e.copy()
                f.update(branch(a,b))
                if pb and not pa:
                    x = -x
                    f[0,1] += 1
                elif pb:
                    x = np.pad(x,((0,0),(1,0)))
                terms.append((f,x))
            if terms:
                nxt[b,pb] = merge(terms)
        dp = nxt
    e,x = dp[lam,0]
    hooks = Counter(hook(lam,i,j)[0] for i,v in enumerate(lam) for j in range(1,v+1))
    e.update(hooks)
    ii,jj = np.nonzero(x)
    shift = int(min(ii)),int(min(jj))
    x = x[shift[0]:,shift[1]:].copy()
    keep = +e
    for h,v in e.items():
        for _ in range(-v):
            y = trydiv(x,h)
            if y is None:
                for g in list(keep):
                    if ray(g)==ray(h):
                        for _ in range(keep.pop(g)):
                            x = binmul(x,g)
                y = trydiv(x,h)
            assert y is not None, ("uncancelled denominator",s,h)
            x = y
    candidates = set(hooks) | {(a,b) for a in range(2*s+1) for b in range(2*s+1) if a+b}
    for h in sorted(candidates,key=lambda h:(sum(h),h),reverse=True):
        while True:
            y = trydiv(x,h)
            if y is None:
                break
            keep[h] += 1
            x = y
    return shift,keep,x,sum(lam)-sum(keep.values())

def specialize(ts,m,k):
    degree = max(k*i+j for i,j,c in ts)
    p = [0]*(degree+1)
    for i,j,c in ts:
        p[k*i+j] += c
    for _ in range(m):
        p = list(accumulate(p))
        assert p.pop()==0
    return p

def certify(x,m):
    ts = [(int(i),int(j),int(x[i,j])) for i,j in zip(*np.nonzero(x))]
    if m==0:
        return min(c for _,_,c in ts)>=0, ("bivariate",len(ts))
    I,L = (n-1 for n in x.shape)
    samples = {}
    direct = 0
    assert m>0
    for k in range(1,L+m+1):
        p = specialize(ts,m,k)
        if min(p,default=0)<0:
            return False, ("negative residual",k,next(i for i,c in enumerate(p) if c<0))
        if k<=L:
            direct += len(p)
        else:
            samples[k] = p
    def val(h,r,k):
        p = samples[k]
        d = h*k+r
        return p[d] if d<len(p) else 0
    def diff(v):
        return [b-a for a,b in zip(v,v[1:])]
    checks = 0
    for h in range(I+1):
        for r in range(L):
            v = [val(h,r,L+1+i) for i in range(m)]
            while v:
                if v[0]<0:
                    return False, ("negative fixed-r difference",h,r,m-len(v),v[0])
                checks += 1
                v = diff(v)
        rows = [[val(h,L+i,L+1+i+j) for j in range(m-i)] for i in range(m)]
        while rows:
            v = rows[0]
            while v:
                if v[0]<0:
                    return False, ("negative mixed difference",h,m-len(rows),len(rows[0])-len(v),v[0])
                checks += 1
                v = diff(v)
            rows = [[b-a for a,b in zip(u,v)] for u,v in zip(rows,rows[1:])]
    return True, (direct,checks)

def full_at(shift,keep,x,m,k):
    ts = [(int(i),int(j),int(x[i,j])) for i,j in zip(*np.nonzero(x))]
    p = specialize(ts,m,k)
    for (a,b),v in keep.items():
        H = a*k+b
        for _ in range(v):
            t = p+[0]*(H-1)
            for i,c in enumerate(p[:-1]):
                t[i+H] -= c
            p = list(accumulate(t))
    return [0]*(shift[0]*k+shift[1])+p

for s in (3,6,7,8,9):
    start = monotonic()
    shift,keep,x,m = raw_core(s)
    print("s",s,"size",2*s*s,"monomial",shift,"removed",sum(keep.values()),
          "core bidegree",tuple(n-1 for n in x.shape),"terms",np.count_nonzero(x),
          "m",m,"factorization seconds",round(monotonic()-start,2),flush=True)
    for k in ((2,5,11) if s!=3 else (2,)):
        p = full_at(shift,keep,x,m,k)
        lo = next(i for i,c in enumerate(p) if c)
        hi = len(p)-1
        d = (lo+hi)//2
        if s==3:
            assert p[46]==22432360729
        print("k",k,"support", (lo,hi),"endpoints",(p[lo],p[hi]),"zeros",p[lo:].count(0),
              "negatives",sum(c<0 for c in p),"audit",[d,p[d]] if k==2 else None,flush=True)
    ok,counts = certify(x,m)
    print("all-k certificate",ok,counts,"total seconds",round(monotonic()-start,2),flush=True)
```
