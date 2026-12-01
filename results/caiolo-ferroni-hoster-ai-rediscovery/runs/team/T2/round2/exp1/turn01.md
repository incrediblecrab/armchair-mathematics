```python
from itertools import product, combinations
from math import comb
from fractions import Fraction
from collections import Counter

def expand(g):
    return tuple(sum(g[j] * comb(6-2*j, i-j)
                     for j in range(4) if j <= i <= 6-j) for i in range(7))

def nested(n, c, h=None):
    sizes = (c, 0, n-c) if h is None else (c, h-c, n-h)
    def rank(v):
        a,b,e = v
        r = min(a+b+e, c-1+b+e, 7)
        return r if h is None else min(r, 6+e)

    flats = []
    for v in product(*(range(k+1) for k in sizes)):
        r = rank(v)
        if all(rank(v[:i]+(v[i]+1,)+v[i+1:]) > r
               for i in range(3) if v[i] < sizes[i]):
            flats.append((r,v))
    flats.sort()
    assert flats[0] == (0,(0,0,0)) and flats[-1] == (7,sizes)
    aug = []
    for r,(a,b,e) in flats:
        p = [int(r == 0)] + [0]*r
        for s,(u,v,w),q in aug:
            if s >= r or u>a or v>b or w>e:
                continue
            d = r-s
            k = (-1 if d%2==0 else 1)*comb(a,u)*comb(b,v)*comb(e,w)
            for i,coef in enumerate(q):
                for j in range(d+1):
                    p[i+j] += k*coef
        aug.append((r,(a,b,e),p))
    H = [0]*8
    for s,(u,v,w),q in aug:
        d = 7-s
        k = (-1)**d * comb(sizes[0],u)*comb(sizes[1],v)*comb(sizes[2],w)
        for i,coef in enumerate(q):
            H[d+i] += k*coef
    g = []
    for i in range(4):
        g.append(H[i]-sum(g[j]*comb(6-2*j,i-j) for j in range(i)))
    assert tuple(H) == expand(g)+(0,) and min(g)>0
    return tuple(g)

def discriminant(g):
    a,b,c,d = g
    if d:
        return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    if c:
        return b*b - 4*a*c
    return 1

counts = Counter()
by_c = Counter()
bad = []
mins = {}
vertices = []
losses = {}
sample = None
def check(n,c,inventory,g):
    global sample
    D = discriminant(g)
    support = len(inventory)
    counts[support] += 1
    by_c[c,support] += 1
    key = (n,c,inventory)
    if min(g)<=0 or D<=0:
        if len(bad)<16:
            bad.append((key,g,D))
        counts['not_strict_positive_cubic'] += 1
    if support not in mins or D < mins[support][0]:
        mins[support] = (D,key,g)
    if key==(12,3,((8,1),(9,1))):
        sample = (key,g,expand(g),D)

for n in range(12,19):
    for c in range(3,7):
        G = nested(n,c)
        B = comb(n-c,7-c)
        vertices.append(((n,c,0),G))
        check(n,c,(),G)
        hs = range(8,n)
        costs = {h:comb(h-c,7-c) for h in hs}
        delta = {}
        for h in hs:
            v = tuple(y-x for x,y in zip(G,nested(n,c,h)))
            delta[h] = v
            if (c,h) in losses:
                assert v == losses[c,h]
            losses[c,h] = v
            w = costs[h]
            vertices.append(((n,c,h),tuple(w*x+B*y for x,y in zip(G,v))))
            for m in range(1,B//w+1):
                check(n,c,((h,m),),tuple(x+m*y for x,y in zip(G,v)))
        for h,k in combinations(hs,2):
            for m in range(1,(B-costs[k])//costs[h]+1):
                p = tuple(x+m*y for x,y in zip(G,delta[h]))
                for l in range(1,(B-m*costs[h])//costs[k]+1):
                    check(n,c,((h,m),(k,l)),tuple(x+l*y for x,y in zip(p,delta[k])))

print("inventories by number of sizes",counts)
print("counts (zero,one,two) by c", {c:tuple(by_c[c,s] for s in range(3)) for c in range(3,7)})
print("minimum discriminants (by number of sizes)",mins)
print("exceptions",bad)
print("explicit feasible mixed example",sample)
print("fractional budget simplex vertices",len(vertices),
      "not strict positive cubics",sum(min(g)<=0 or discriminant(g)<=0 for _,g in vertices))

def evaluation(g,z):
    a,b,c,d = g
    p,q = z.numerator,z.denominator
    return ((d*p+c*q)*p+b*q*q)*p+a*q**3

grid = sorted({Fraction(-p,q) for p in range(1,33) for q in range(1,33)})
positive = [z for z in grid if all(evaluation(g,z)>0 for _,g in vertices)]
negative = [z for z in grid if all(evaluation(g,z)<0 for _,g in vertices)]
pairs = [(u,v) for u in positive for v in negative if u<v]
if pairs:
    u,v = min(pairs,key=lambda pair:sum(abs(z.numerator)+z.denominator for z in pair))
    print("universal vertex separators",u,v)
    for name,f in [("leading",lambda g:g[3]),("positive at u",lambda g:evaluation(g,u)),
                   ("negative at v",lambda g:-evaluation(g,v)),("constant",lambda g:g[0])]:
        print("minimum scaled",name,min((f(g),key) for key,g in vertices))
else:
    print("no common separator pair on rational grid")
```
