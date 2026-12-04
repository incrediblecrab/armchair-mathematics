```python
from collections import Counter
from itertools import accumulate
from math import comb

def lr(lam, mu, nu, M=1, stop=None):
    # q[j] is the length of the row prefix with entries <= j.
    L, U, content = (tuple(M*x for x in p) for p in (lam, nu, mu))
    n = len(L)
    W = tuple(u-l for u,l in zip(U,L))
    assert len(content) == 4 and sum(W) == sum(content)
    if any(U[i+4] > L[i] for i in range(n-4)):
        return 0
    low, high = [], []
    for i in range(n):
        low.append(tuple(max(0,U[i+4-j]-L[i]) if i+4-j<n else 0
                         for j in (1,2,3)))
        high.append(tuple(min(W[i],L[i-j]-L[i]) if i>=j else W[i]
                          for j in (1,2,3)))
    fl, fh = [(0,0,0)]*(n+1), [(0,0,0)]*(n+1)
    for i in reversed(range(n)):
        fl[i] = tuple(x+y for x,y in zip(low[i],fl[i+1]))
        fh[i] = tuple(x+y for x,y in zip(high[i],fh[i+1]))
    def visit(i, rem, prev, limit):
        a,b,c,d = rem
        w = W[i]
        cap = high[i]
        if i:
            g = L[i-1]-L[i]
            cap = (min(cap[0],g), min(cap[1],g+prev[0]),
                   min(cap[2],g+prev[1]))
            if w > g+prev[2]:
                return 0
        # A j-block in reverse row reading must not consume more than the
        # previous rows' surplus of j-1 over j, for j=2,3,4.
        bmax = min(b,content[0]-a-content[1]+b)
        cmax = min(c,content[1]-b-content[2]+c)
        dmax = min(d,content[2]-c-content[3]+d)
        s = (a,a+b,a+b+c)
        h = tuple(min(cap[t],s[t]-fl[i+1][t]) for t in range(3))
        l = tuple(max(low[i][t],s[t]-fh[i+1][t]) for t in range(3))
        xlo, xhi = l[0], min(h[0],a)
        zlo, zhi = max(l[2],w-dmax), min(h[2],w)
        ylo, yhi = max(l[1],xlo,zlo-cmax), min(h[1],xhi+bmax,zhi)
        total = 0
        for y in range(ylo,yhi+1):
            for x in range(max(xlo,y-bmax),min(xhi,y)+1):
                for z in range(max(zlo,y), min(zhi,y+cmax)+1):
                    if i+1 == n:
                        return 1  # future prefix bounds force the entire row
                    total += visit(i+1,(a-x,b-y+x,c-z+y,d-w+z),(x,y,z),
                                   None if limit is None else limit-total)
                    if limit is not None and total >= limit:
                        return limit
        return total
    return visit(0,content,(0,0,0),stop)

def shape(a,b,d,r):
    L = tuple(i*a for i in (4,3,2,1,0))
    return L,(6*a+b-d,4*a+b+d-1,3*b+1-r,r),tuple(l+2*a+b for l in L)

seed = shape(1,1,0,2)
print("seed",seed,[lr(*seed,M=m) for m in range(7)],flush=True)
hits = []
hist = Counter()
for a in range(1,10):
    local = Counter()
    for b in range(1,a+1):
        for d in range(a+1):
            for r in range((3*b+1)//2+1):
                obj = shape(a,b,d,r)
                mu = obj[1]
                if not all(x>=y for x,y in zip(mu,mu[1:])):
                    continue
                c = lr(*obj,stop=4)
                local[c] += 1
                if c == 3:
                    v = lr(*obj,M=2)
                    hits.append(((a,b,d,r),v))
                    if v not in (5,6):
                        print("COUNTEREXAMPLE",obj,(1,c),(2,v),flush=True)
                        raise SystemExit
    hist.update(local)
    print("a",a,"c1 histogram (4 means >=4)",sorted(local.items()),
          "hits",[(p[1:],v) for p,v in hits if p[0]==a],flush=True)
print("total",sorted(hist.items()),"c2 among hits",Counter(v for p,v in hits),flush=True)
for p,v in hits:
    if p[0] <= 4:
        seq = [lr(*shape(*p),M=m) for m in range(7)]
        expected = [2*m+1 if v==5 else comb(m+2,2) for m in range(7)]
        if seq != expected:
            print("DEVIATION",p,shape(*p),seq,flush=True)
            break
else:
    print("all a<=4 hits agree through the degree bound",flush=True)
```
