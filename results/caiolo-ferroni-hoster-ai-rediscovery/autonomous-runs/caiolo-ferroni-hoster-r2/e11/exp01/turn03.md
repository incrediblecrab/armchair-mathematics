```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from fractions import Fraction
from itertools import product, combinations
from math import comb, log, sqrt, factorial
from time import monotonic
import numpy as np

start = monotonic()
B = 1 << 96
J = [1, 1]
for e in range(2, 22):
    J.append(J[-1] - B * J[-2])
A = [(-1)**(e+1)*v for e,v in enumerate(J)]
L = [0]+[(-1)**(e+1)*J[e-1] for e in range(1,22)]

@cache
def splits(a):
    ct = tuple(sorted(Counter(a).items()))
    out = []
    for z in product(*(range(v+1) for _,v in ct)):
        take, left, w = [], [], 1
        for (i,v),j in zip(ct,z):
            take += [i]*j
            left += [i]*(v-j)
            w *= comb(v,j)
        out.append((tuple(take),tuple(left),w))
    return out

@cache
def selection(a):
    if not a:
        return (1,)
    m,lo = a[-1]
    if lo>m:
        return ()
    old = selection(a[:-1])
    if not old:
        return ()
    ans = [0]*(len(old)+m)
    for j in range(lo,m+1):
        v = comb(m,j)
        for i,k in enumerate(old):
            ans[i+j] += k*v
    return tuple(ans)

@lru_cache(maxsize=2048)
def moves(d,o,h):
    total = sum(o)+sum(h)
    def rk(i,j):
        return min(d,i+j)-int(bool(h) and i==d and j==0)
    out = Counter()
    for X,H,w in splits(h):
        for Y,O,v in splits(o):
            i,j = len(X),len(Y)
            if i+j==0:
                continue
            s = rk(i,j)
            flags = tuple(sorted([(m,1+int(rk(i-1,j)<s)) for m in X] +
                                 [(m,1+int(rk(i,j-1)<s)) for m in Y]))
            p = selection(flags)
            if not p:
                continue
            nd, f = d-s, sum(X)+sum(Y)
            if nd==0:
                no,nh,f = (),(),total
            elif h and not j and i<d:
                no,nh = O,H
            else:
                no,nh = tuple(sorted(O+H)),()
            if nd==1:
                f += sum(nh)
                no,nh = (sum(no),),()
            for c,b in enumerate(p):
                if b:
                    assert c>s
                    out[f-c,nd,no,nh,c-s] += v*w*b
    return tuple(out.items())

@cache
def inv(k,d,o,h,last=False):
    if not (k or o or h):
        return 1
    edge = L if last else A
    s = sum(comb(k,v)*edge[v]*inv(k-v,d,o,h) for v in range(1,k+1))
    if d:
        for (f,nd,no,nh,e),b in moves(d,o,h):
            for v in range(k+1):
                s += b*comb(k,v)*edge[e+v]*inv(k-v+f,nd,no,nh)
    return s

def coefficients(m,h):
    o = list(m)
    for a in h:
        o.remove(a)
    s = inv(0,4,tuple(o),h,True)
    g = []
    for j in range((sum(m)-5)//2+1):
        s,v = divmod(s,B)
        assert v <= factorial(21)
        g.append(v)
    assert s==0 and min(g)>0
    return tuple(g)

def partitions(total,n,lo=1):
    if n==1:
        if total>=lo:
            yield (total,)
        return
    for v in range(lo,total//n+1):
        for tail in partitions(total-v,n-1,v):
            yield (v,)+tail

def make(m):
    n = len(m)
    g = coefficients(m,())
    types = Counter(combinations(m,4))
    triples = Counter(combinations(m,3))
    ds, caps, incident = [], [], defaultdict(list)
    for i,(h,num) in enumerate(types.items()):
        ds.append(tuple(a-b for a,b in zip(coefficients(m,h),g)))
        use = Counter(combinations(h,3))
        caps.append(min([num]+[triples[z]//q for z,q in use.items()]))
        for z in use:
            incident[z].append(i)
    roots = np.roots(g[::-1])
    assert all(abs(z.imag)<1e-8 and z.real<0 for z in roots)
    return (m,g,ds,caps,[(v,incident[z]) for z,v in triples.items()],
            sorted(-float(z.real) for z in roots))

def margin(data,t,j):
    m,g,ds,caps,cover,_ = data
    D = len(g)-1
    if t is None:
        w = [0]*D+[(-1)**(j+D)]
    else:
        a,b = t.as_integer_ratio()
        w = [(-1)**j*a**i*b**(D-i) for i in range(D+1)]
    def dot(p):
        return sum(a*b for a,b in zip(w,p))
    base = dot(g)
    if base<=0:
        return Fraction(-1)
    loss = [max(0,-dot(p)) for p in ds]
    left = comb(len(m),3)//4
    cost = 0
    for i in sorted(range(len(ds)), key=loss.__getitem__, reverse=True):
        k = min(left,caps[i])
        cost += k*loss[i]
        left -= k
        if not left:
            break
    cover4 = sum(v*max(loss[i] for i in inds) for v,inds in cover)
    return Fraction(4*base - min(4*cost,cover4),4*base)

def propose(lo,hi):
    if lo>=hi:
        return []
    mid = sqrt(lo*hi)
    easy = [Fraction(2)**k for k in range(-24,10)]
    options = [q for q in easy if lo<float(q)<hi]
    options.sort(key=lambda q: abs(log(float(q)/mid)))
    for i in [32]+list(range(1,64)):
        v = lo*(hi/lo)**(i/64)
        for denom in (max(8,int(2/v)+1),max(64,int(8/v)+1),10000000):
            q = Fraction(v).limit_denominator(denom)
            if lo<float(q)<hi and q not in options:
                options.append(q)
    return [-q for q in options]

worst = (Fraction(2),None)
counts = Counter()
unresolved = []
for r in range(9,18):
    row = [make(m) for n in (8,9,10) for m in partitions(r+4,n)]
    D = (r-1)//2
    shared = []
    individual = 0
    for j in range(D+1):
        def choices(group):
            if j==0:
                return [Fraction(0)]
            if j==D:
                return [None]
            return propose(max(v[-1][j-1] for v in group),
                           min(v[-1][j] for v in group))
        def attempt(group):
            for t in choices(group):
                lowest = Fraction(2)
                for v in group:
                    b = margin(v,t,j)
                    if b<=0:
                        break
                    if b<lowest:
                        lowest,arg = b,v[0]
                else:
                    return (str(t),lowest,arg)
            return ()
        result = attempt(row)
        if result:
            t,b,arg = result
            shared.append(t)
            if b<worst[0]:
                worst = b,(r,j,t,arg)
        else:
            shared.append("individual")
            for v in row:
                ans = attempt([v])
                if ans:
                    t,b,arg = ans
                    individual += 1
                    if b<worst[0]:
                        worst = b,(r,j,t,arg)
                else:
                    unresolved.append((r,j,v[0]))
    for m,g,ds,*_ in row:
        counts[len(m),"patterns"]+=1
        counts[len(m),"corrections"]+=len(ds)
        counts[len(m),"signs"]+=D+1
    print("rank",r,"patterns",len(row),"common rational separators",shared,
          "individual checks",individual,"unresolved",len(unresolved),
          "seconds",round(monotonic()-start,1),flush=True)
print("totals",sorted(counts.items()),"worst certified ratio",worst,
      "unresolved",unresolved[:20])
```


