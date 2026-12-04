```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, gcd, prod
from time import monotonic

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def slots(d):
    x,y,z = d
    for m in (range(5-x) if x else (None,)):
        for B in (range(5-max(y,z)) if y or z else (None,)):
            for H in (range(5-z-B) if z else (None,)):
                for F in (range(5-y-B) if y else (None,)):
                    n = 4-B-H-z-m-x if x and z else None
                    if n is not None and n<0:
                        continue
                    for t in product(*(range(-3,-u) if u and k<2 else
                                       range(1,4-u) if u else (None,)
                                       for k,u in enumerate(d))):
                        yield (m,B,H,F,n),t

def layers(d,fixed,t):
    x,y,z = d
    m,B,H,F,n = fixed
    free = tuple(i for i,ok in enumerate((not(x or z),not y,not x,not y,not z)) if ok)
    P = [Counter() for _ in range(3)]
    for j in range(5):
        for b in range(5-j):
            for c in range(5-j-b):
                f = 4-j-b-c
                J = (j,b,c,f)
                deg0 = tuple(a if N is None else 0 for a,N in zip(J,fixed))
                base = prod(C(N,a) for a,N in zip(J,fixed) if N is not None)
                if not base:
                    continue
                for lb,lc,lf in product(range(b+1),range(c+1),range(f+1)):
                    l = lb+lc+lf
                    g1 = j+l
                    w = base*C(b,lb)*C(c,lc)*C(f,lf)
                    dn = 0
                    if n is not None:
                        w *= C(n,4-B-H-z-g1)
                    elif x:
                        dn = g1-m-x
                    elif z:
                        dn = 4-B-H-z-g1
                    if not w or dn<0:
                        continue
                    for h in range(j+c+1):
                        da = 4-B-F-y-h if y else 0
                        widths = (l-x,j+c-h-y,f-lf-z)
                        if da<0 or min(widths)<0:
                            continue
                        deg = deg0+(dn,da)
                        starts = (-g1,-j-c,0)
                        for oi,o in enumerate((-1,0,1)):
                            ranges = [range(W+1) if not u else (s+o-a,)
                                      for W,u,s,a in zip(widths,d,t,starts)]
                            for v in product(*ranges):
                                vcoef = w*C(j+c,h)*prod(C(W,g) for W,g in zip(widths,v))
                                if not vcoef:
                                    continue
                                shift = (g1,-h)+tuple(a+g-o for a,g in zip(starts,v))
                                P[oi][deg,tuple(shift[k] for k in free)] += vcoef
    return free,P

@cache
def unions(a,b):
    if not a:
        return (((),1),)
    return tuple(((s,)+tail,C(s,a[0])*C(a[0],a[0]+b[0]-s)*w)
                 for s in range(max(a[0],b[0]),a[0]+b[0]+1)
                 for tail,w in unions(a[1:],b[1:]))

@cache
def sig(e,g):
    return tuple(a+b for a,b in zip(e,g)),tuple(abs(a-b)//2 for a,b in zip(e,g))

@cache
def mat(H,p):
    rows = []
    for r in range(H+1):
        row = tuple(factorial(k)*C(r,k)*factorial(H-k)*C(k+p+H,H-r) for k in range(H+1))
        g = gcd(*row)
        rows.append(tuple(a//g for a in row))
    return rows

@cache
def col(H,p,k):
    return tuple(prod(mat(h,b)[r][u] for h,b,r,u in zip(H,p,R,k))
                 for R in product(*(range(h+1) for h in H)))

def certify(P):
    fibers = defaultdict(Counter)
    L,M,R = [list(X.items()) for X in P]
    def add(a,e,b,g,w):
        s,k = sig(e,g)
        for u,nu in unions(a,b):
            fibers[u,s][k] += w*nu
    for i,((a,e),v) in enumerate(M):
        add(a,e,a,e,v*v)
        for k in range(i):
            (b,g),w = M[k]
            add(a,e,b,g,2*v*w)
    for (a,e),v in L:
        for (b,g),w in R:
            add(a,e,b,g,-v*w)
    stats = Counter()
    neg = None
    for (u,s),q in fibers.items():
        terms = [(k,w) for k,w in q.items() if w]
        if not terms:
            continue
        H = tuple(map(max,zip(*(k for k,w in terms))))
        p = tuple(a%2 for a in s)
        vec = [0]*prod(h+1 for h in H)
        for k,w in terms:
            for i,a in enumerate(col(H,p,k)):
                vec[i] += w*a
        stats['nonzero fibers'] += 1
        stats['positive basis'] += sum(a>0 for a in vec)
        stats['negative basis'] += sum(a<0 for a in vec)
        if neg is None and min(vec)<0:
            ix = vec.index(min(vec))
            R0 = list(product(*(range(h+1) for h in H)))[ix]
            neg = (u,s,H,p,R0,min(vec),sorted(terms))
    return stats,neg

start = monotonic()
grand = Counter()
for d in ((0,0,2),(0,0,1),(0,2,0),(2,0,0),(0,1,0),(1,0,0)):
    stats = Counter()
    first = None
    for fixed,t in slots(d):
        free,P = layers(d,fixed,t)
        stats['slots'] += 1
        if not P[0] or not P[2]:
            continue
        stats['live'] += 1
        s,neg = certify(P)
        stats.update(s)
        if neg is not None and first is None:
            first = (fixed,t,free,neg)
            print("first negative fiber in pattern",d,first,flush=True)
    grand.update(stats)
    print("single deficit",d,dict(stats),"seconds",round(monotonic()-start,1),flush=True)
print("single-deficit total",dict(grand))
```
