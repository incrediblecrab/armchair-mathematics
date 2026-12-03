```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement as cwr, product

# Independent tree generator: attach one leaf in every possible position
# and identify the resulting free trees by their center-rooted codes.
def centers(g):
    v = set(range(len(g)))
    while len(v) > 2:
        v -= {i for i in v if sum(w in v for w in g[i]) <= 1}
    return tuple(v)

def code(g, mid, labels):
    def go(x, p):
        return labels[x], tuple(sorted(go(y,x) for y in g[x] if y != p))
    return min(go(x,-1) for x in mid)

@cache
def trees(j):
    if j == 1:
        return [((),)]
    found = {}
    for g in trees(j-1):
        for i in range(j-1):
            t = list(g) + [(i,)]
            t[i] += (j-1,)
            t = tuple(t)
            found[code(t, centers(t), [0]*j)] = t
    return list(found.values())

def profiles(n, bound):
    for a in range(4,n//2+1):
        for b in range(a,n-a+1):
            t = n-a-b
            for c in range(1,n+t):
                h = n+t-c
                for q in range(max(0,3-t),h+1):
                    e = h-q-3*t
                    if e < b+t or (bound and 2*e > c*(n-4)):
                        continue
                    assert t <= 1
                    yield a,b,t,c,h,q,e

# Combine isomorphism types as unordered multisets, with exact component
# count. Additional signature entries can record lower/upper degree sums.
def forests(hist, c, target, limits):
    @cache
    def go(k, need):
        if k == 0:
            return int(not any(need))
        if k == 1:
            return hist.get(need,0)
        num = 0
        for sig,mul in hist.items():
            for j in range(1,k+1):
                left = tuple(x-j*y for x,y in zip(need,sig))
                if min(left) >= 0:
                    num += mul*go(k-j,left)
        assert num % k == 0
        return num//k
    return sum(go(c, target + tail) for tail in product(*(range(v+1) for v in limits)))

def orient(g):
    bits = {0:0}
    work = [0]
    for i in work:
        for j in g[i]:
            if j not in bits:
                bits[j] = 1-bits[i]
                work.append(j)
    for k in (0,1):
        yield tuple(i for i in bits if bits[i]==k), tuple(i for i in bits if bits[i]!=k)

def counts(n, a,b,t,c,h,q,e, decorated):
    r,s = b+t,a+t
    hist = [Counter() for _ in range(3)]
    for j in range(1, min(r+s-c+1, n-4 if decorated else r+s)+1):
        for g in trees(j):
            mid = centers(g)
            kinds = [dict() for _ in hist]
            for R,C in orient(g):
                if len(R)>r or len(C)>s: continue
                loc = [int(i in C) for i in range(j)]
                for zr,zc in product((-1,)+R if t else (-1,), (-1,)+C if t else (-1,)):
                    if zr>=0 and zc in g[zr]: continue
                    tag = [int(i in (zr,zc)) for i in range(j)]
                    sig = (len(R),len(C),int(zr>=0),int(zc>=0))
                    if not decorated:
                        key = code(g,mid,list(zip(loc,tag)))
                        lr = sum(max(0,len(g[i])-4) for i in R)
                        lc = sum(max(0,len(g[i])-4) for i in C)
                        kinds[0][key] = sig
                        kinds[1][key] = sig+(lr,lc)
                        if (all(4<=len(g[i])+b-1+(i==zr) for i in R) and
                            all(4<=len(g[i])+a-1+(i==zc) for i in C)):
                            kinds[2][key] = sig+(lr,lc)
                        continue
                    for er in range(min(e-r,n-4-j)+1):
                        for ec in range(min(e-s,n-4-j-er)+1):
                            for xx,yy in product(cwr(R,er), cwr(C,ec)):
                                delta = [1]*j
                                for i in xx+yy: delta[i] += 1
                                key = code(g,mid,list(zip(loc,tag,delta)))
                                ds = sig+(er,ec)
                                kinds[0][key] = ds
                                if any(len(g[i])>3+delta[i] for i in range(j)): continue
                                kinds[1][key] = ds
                                if (all(3+delta[i]-len(g[i])<=b-1+(i==zr) for i in R)
                                    and all(3+delta[i]-len(g[i])<=a-1+(i==zc) for i in C)):
                                    kinds[2][key] = ds
            for HH,dd in zip(hist,kinds):
                HH.update(dd.values())
    if decorated:
        return tuple(forests(hh,c,(r,s,t,t,e-r,e-s),()) for hh in hist)
    return (forests(hist[0],c,(r,s,t,t),()),
            *(forests(hh,c,(r,s,t,t),(e-r,e-s)) for hh in hist[1:]))

print("free-tree check, orders 1..13:",[len(trees(i)) for i in range(1,14)],flush=True)
for n in range(10,14):
    total = [0]*3
    for a,b,t,c,h,q,e in profiles(n,n==13):
        vals = counts(n,a,b,t,c,h,q,e,n==13)
        print("profile",(n,a,b,t,q,h),"counts",vals,flush=True)
        total = [u+v for u,v in zip(total,vals)]
    print("order total",n,total,flush=True)
```
