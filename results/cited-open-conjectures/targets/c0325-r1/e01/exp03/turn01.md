```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import gcd

def cross(a, b):
    x,y,z = a
    X,Y,Z = b
    return (y*Z-z*Y, z*X-x*Z, x*Y-y*X)

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def primitive(a):
    g = gcd(*a)
    if next(x for x in a if x) < 0:
        g = -g
    return tuple(x//g for x in a)

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def ids(m):
    return [b.bit_length()-1 for b in bits(m)]

def conv(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)

vertices = [(1,0,1),(1,1,1),(0,1,1),(-1,0,1),(-1,-1,1),(0,-1,1)]
pairs = list(combinations(range(6),2))
H = [primitive(cross(vertices[i],vertices[j])) for i,j in pairs]+[(0,0,1)]
assert len(set(H)) == 16
ALL = (1<<16)-1

pencils = {}
for i,j in combinations(range(16),2):
    v = primitive(cross(H[i],H[j]))
    pencils[v] = pencils.get(v,0) | (1<<i) | (1<<j)

# Enumerate the parent chambers at vertex-edge flags. The three
# integers used for each sign are its successive infinitesimal terms.
parent = set()
for v,F in pencils.items():
    for i in ids(F):
        d = cross(v,H[i])
        for s in (-1,1):
            for e in (-1,1):
                m = sum(1<<j for j,h in enumerate(H)
                        if (dot(h,v) or s*dot(h,d) or e*dot(h,H[i])) > 0)
                parent.update((m,ALL^m))
assert len(parent) == 2*(1+sum(f.bit_count()-1 for f in pencils.values()))

# All twelve symmetries act by linear coordinate changes fixing infinity.
perms = []
for k in range(6):
    for s in (-1,1):
        perms.append([1<<pairs.index(tuple(sorted(((k+s*i)%6,(k+s*j)%6))))
                      for i,j in pairs])

def private_blocks(m, p, flats, a):
    # Each pencil through p must be monochromatic away from p.
    choices = [0]
    for f in flats:
        if f&p:
            g = f^p
            choices += [x|g for x in choices if (x|g).bit_count() <= a]
    other = [f for f in flats if not f&p]
    for x in choices:
        if x.bit_count() != a:
            continue
        y = m^p^x
        if all(min((f&x).bit_count(),(f&y).bit_count()) == 1 for f in other):
            return x,y

def glued(u, w):
    q = conv(u,w)
    return tuple(x+y for x,y in zip(q+(0,), (0,)+q[::-1]))

def details(m,p,x,y,flats,profiles,reps,seed_target,target):
    print("Forms by original ID:", {i:H[i] for i in ids(m)})
    print("Blocks:", ids(p),ids(x),ids(y))
    print("Rank-two flats:", sorted(ids(f) for f in flats))
    print("Seed target:",seed_target,"glued target:",target)
    print("U profiles: (coefficients, multiplicity on positive side, example positive-sign IDs)")
    for u,c in sorted(profiles.items()):
        print(u,c,ids(reps[u]))
    hist = Counter()
    for u,w in combinations_with_replacement(profiles,2):
        poly = glued(u,w)
        k = next((i for i in range(len(target)) if poly[i]!=target[i]),None)
        weight = profiles[u]*profiles[w]*(1 if u==w else 2)
        hist[(k,None if k is None else poly[k])] += weight
    print("Ordered positive base pairs by (first mismatch degree, actual coefficient):",
          dict(hist))
    assert sum(hist.values()) == sum(profiles.values())**2

stats = Counter()
exception = []
seen = set()
def search():
    for k in range(8,13):
        for I in combinations(range(15),k):
            finite = sum(1<<i for i in I)
            if finite in seen:
                continue
            orbit = {sum(perm[i] for i in I) for perm in perms}
            seen.update(orbit)
            wt = len(orbit)
            for infinity in (0,1<<15):
                m = finite|infinity
                n = m.bit_count()
                stats["arrangements"] += wt
                flats = [g for f in pencils.values() if (g:=f&m).bit_count()>=2]
                # For private block sizes a,b, the sum of (flat size - 1)
                # equals the number of cross-block pairs: n-1 + a*b.
                e2 = sum(f.bit_count()-1 for f in flats)
                a = next((a for a in range(1,(n-1)//2+1)
                          if n-1+a*(n-1-a)==e2),None)
                if a is None:
                    continue
                b = n-1-a
                half_target = conv((1,)*(a+1),(1,)*(b+1))
                seed_target = conv((1,1),half_target)
                target = conv(seed_target,half_target)
                chambers = None
                for p in bits(m):
                    blocks = private_blocks(m,p,flats,a)
                    if blocks is None:
                        continue
                    x,y = blocks
                    if chambers is None:
                        chambers = {v&m for v in parent}
                        assert len(chambers) == 2*(1+e2)
                        stats["nice arrangements"] += wt
                    stats["nice (arrangement,singleton)"] += wt
                    positive = [c for c in chambers if c&p]
                    profiles = Counter()
                    reps = {}
                    for c in positive:
                        h = [0]*n
                        for z in positive:
                            h[(c^z).bit_count()] += 1
                        u = tuple(h)
                        profiles[u] += 1
                        reps[u] = c
                    def seed_poly(u):
                        return tuple(i+j for i,j in zip(u+(0,), (0,)+u[::-1]))
                    seed_ok = any(seed_poly(u)==seed_target for u in profiles)
                    if seed_ok:
                        stats["seed product attained"] += wt
                    if half_target in profiles:
                        assert glued(half_target,half_target)==target and seed_ok
                        stats["balanced product witness"] += wt
                        continue
                    good = next(((u,w) for u,w in combinations_with_replacement(profiles,2)
                                 if u[1]+w[1]+u[-1]*w[-1]==5 and glued(u,w)==target),None)
                    if good:
                        stats["glued product without balanced witness"] += wt
                        if len(exception)<2:
                            exception.append((ids(m),ids(p),seed_ok,good))
                    else:
                        stats["glued product impossible"] += wt
                        print("GLUED FAILURE; seed product attained:",seed_ok)
                        details(m,p,x,y,flats,profiles,reps,seed_target,target)
                        return
    print("Exhausted 8–12 finite pair-lines, with and without infinity.")
search()
print("Counts (all labeled subsets, expanded by symmetry):",dict(stats))
print("First unbalanced successes:",exception)
```
