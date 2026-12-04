```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from math import factorial, prod

# An internally bad label is impossible before any other L-orbit is
# assigned. Enumerate exactly the possible sources of these collisions.
X = tuple(range(16))
edges = list(combinations(X, 2))
def mul(a,b):
    return tuple(b[x] for x in a)
def cyc(*cycles):
    v = list(X)
    for c in cycles:
        for i,x in enumerate(c):
            v[x] = c[(i+1)%len(c)]
    return tuple(v)
def shape(a):
    s, lengths = 0, []
    for x in X:
        if s>>x & 1:
            continue
        y,k = x,0
        while not s>>y & 1:
            s |= 1<<y
            y,k = a[y],k+1
        lengths.append(k)
    return tuple(sorted(lengths, reverse=True))
def centralizer(sh):
    return prod(i**k*factorial(k) for i,k in Counter(sh).items())
def fixed_edges(sh):
    k = sh.count(1)
    return k*(k-1)//2+sh.count(2)

T = [cyc(e) for e in edges]
W = {mul(t,u) for t in T for u in T if t!=u}
assert len(W)==6580
ellinv = tuple((x-1)%13 if x<13 else x for x in X)
wcount = Counter(shape(mul(ellinv,w)) for w in W)

# Count affine maps by cycle shape without assuming that S16-conjugate
# affine maps are conjugate inside H.
Hsh = Counter()
for b in permutations(range(1,16),4):
    span=[0]
    for v in b:
        if v in span:
            break
        span += [s^v for s in span]
    else:
        for a in X:
            Hsh[shape(tuple(x^a for x in span))]+=1
assert sum(Hsh.values())==322560

seen=set()
classes=defaultdict(list)
for w in sorted(W):
    if w in seen:
        continue
    orbit=set()
    for k in range(13):
        for s in permutations((13,14,15)):
            g = tuple((x+k)%13 for x in range(13))+s
            gi = tuple(g.index(i) for i in X)
            orbit.add(mul(mul(gi,w),g))
    seen |= orbit
    sh=shape(mul(ellinv,w))
    if Hsh[sh]:
        classes[sh].append((w,len(orbit)))
assert seen==W

tot=0
for sh,ws in sorted(classes.items()):
    m,rem=divmod(centralizer(sh)*Hsh[sh],322560)
    assert not rem and wcount[sh]==sum(n for _,n in ws)
    fe=fixed_edges(sh)
    tot+=wcount[sh]*m*fe
    print("cycle type",sh,"w count",wcount[sh],"C(L)-orbits",len(ws),
          "fixed affine cosets (both parities)",m,"forbidden edges per coset",fe,
          "fixed-coset enumerations on representatives",len(ws)*m)
print("label-obstruction incidences for exponent 1 (both parities; repetitions counted):",tot)
print("all 12 exponents:",12*tot)
```

