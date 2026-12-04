```python
from itertools import product
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, gcd, prod
from time import monotonic

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def cases(d):
    x,y,z = d
    for m in (range(5-x) if x else [None]):
        for B in (range(5-max(y,z)) if y or z else [None]):
            for H in (range(5-z-B) if z else [None]):
                for F in (range(5-y-B) if y else [None]):
                    n = 4-B-H-z-m-x if x and z else None
                    if n is not None and n<0:
                        continue
                    for t in product(*[range(-3,-u) if u and k<2 else
                                       range(1,4-u) if u else [None]
                                       for k,u in enumerate(d)]):
                        yield (m,B,H,F,n),t

def layers(d,fixed,t):
    x,y,z = d
    m,B,H,F,n = fixed
    free = tuple(k for k,b in enumerate((not(x or z),not y,not x,not y,not z)) if b)
    out = [Counter() for _ in range(3)]
    for j,b,c in product(range(5),repeat=3):
        f = 4-j-b-c
        if f<0: continue
        deg0 = tuple(a if N is None else 0 for a,N in zip((j,b,c,f),fixed))
        base = prod(C(N,a) for a,N in zip((j,b,c,f),fixed) if N is not None)
        if not base: continue
        for lb,lc,lf in product(range(b+1),range(c+1),range(f+1)):
            l = lb+lc+lf
            g1 = j+l
            w = base*C(b,lb)*C(c,lc)*C(f,lf)
            if n is not None:
                w *= C(n,4-B-H-z-g1)
                dn = 0
            elif x:
                dn = g1-m-x
            elif z:
                dn = 4-B-H-z-g1
            else:
                dn = 0
            if not w or dn<0: continue
            for h in range(j+c+1):
                da = 4-B-F-y-h if y else 0
                if da<0: continue
                deg = deg0+(dn,da)
                widths = (l-x,j+c-h-y,f-lf-z)
                if min(widths)<0: continue
                starts = (-j-l,-j-c,0)
                for oi,o in enumerate((-1,0,1)):
                    ranges = [range(W+1) if not u else (s+o-a,)
                              for W,u,s,a in zip(widths,d,t,starts)]
                    for v in product(*ranges):
                        w1 = w*C(j+c,h)*prod(C(W,g) for W,g in zip(widths,v))
                        if not w1: continue
                        shift = (g1,-h)+tuple(a+g-o for a,g in zip(starts,v))
                        out[oi][deg,tuple(shift[k] for k in free)] += w1
    return free,out

# Expand C(X,a)C(X,b) by the size of the union of the two chosen subsets.
@cache
def unions(a,b):
    if not a: return (((),1),)
    return tuple(((s,)+tail,C(s,a[0])*C(a[0],a[0]+b[0]-s)*w)
                 for s in range(max(a[0],b[0]),a[0]+b[0]+1)
                 for tail,w in unions(a[1:],b[1:]))
@cache
def sig(a,b):
    return tuple(x+y for x,y in zip(a,b)),tuple(abs(x-y)//2 for x,y in zip(a,b))

# For q=2v+p disagreements, divide C(q,v-k) by the common positive
# C(q,v)/(v+p+1)^rising_H. The remaining polynomial has the following
# coefficients in C(v,r). Divide each basis row by its positive gcd.
@cache
def mat(H,p):
    rows = []
    for r in range(H+1):
        row = tuple(factorial(k)*C(r,k)*factorial(H-k)*C(k+p+H,H-r)
                    for k in range(H+1))
        g = gcd(*row)
        rows.append(tuple(a//g for a in row))
    return rows

@cache
def col(H,p,k):
    return tuple(prod(mat(h,b)[r][u] for h,b,r,u in zip(H,p,R,k))
                 for R in product(*(range(h+1) for h in H)))

def certify(free,P):
    # Condition on union sizes for the unbounded powers, and on the total
    # marked shift in each free pool. Compare the FULL two-copy determinant.
    fibers = defaultdict(Counter)
    for X,Y,sign in ((P[1],P[1],1),(P[0],P[2],-1)):
        for (a,e),v in X.items():
            for (b,g),w in Y.items():
                s,k = sig(e,g)
                mul = sign*v*w
                for u,nw in unions(a,b):
                    fibers[u,s][k] += mul*nw
    stats = Counter()
    neg = None
    for key,terms in fibers.items():
        terms = [(k,w) for k,w in terms.items() if w]
        if not terms: continue
        H = tuple(max(k[i] for k,w in terms) for i in range(len(free)))
        p = tuple(a%2 for a in key[1])
        vec = [0]*prod(h+1 for h in H)
        for k,w in terms:
            for i,a in enumerate(col(H,p,k)):
                vec[i] += w*a
        stats['nonzero fibers'] += 1
        stats['positive basis'] += sum(a>0 for a in vec)
        stats['negative basis'] += sum(a<0 for a in vec)
        if min(vec)<0 and neg is None:
            ix = vec.index(min(vec))
            R = list(product(*(range(h+1) for h in H)))[ix]
            neg = (key,H,p,R,min(vec),terms)
    return stats,neg

start = monotonic()
for d in sorted(product(range(3),repeat=3),key=lambda d:(-sum(bool(u) for u in d),d)):
    if not any(d): continue
    stats = Counter()
    first = None
    for fixed,t in cases(d):
        free,P = layers(d,fixed,t)
        a,b,c = map(len,P)
        stats['centers'] += 1
        stats['cross terms'] += a*c+b*b
        if not (a and c): continue
        stats['live'] += 1
        if sum(bool(u) for u in d)==1: continue
        s,neg = certify(free,P)
        stats.update(s)
        if neg and first is None: first = (fixed,t,free,neg)
    print("deficits",d,dict(stats),"first negative",first,"sec",round(monotonic()-start,1),flush=True)
```
