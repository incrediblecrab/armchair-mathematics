```python
from itertools import combinations, product
from collections import Counter
from math import gcd, isqrt
from pathlib import Path

print("Local input files:", sorted(p.name for p in Path.cwd().iterdir() if p.is_file())[:60])

def cross(p, q):
    a,b,c = p
    x,y,z = q
    return (b*z-c*y, c*x-a*z, a*y-b*x)

def dot(p,q):
    return sum(a*b for a,b in zip(p,q))

def prim(v):
    g = gcd(*v)
    assert g
    s = 1 if next(x for x in v if x) > 0 else -1
    return tuple(s*x//g for x in v)

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def geometry(points):
    pts = [(*p,1) for p in points]
    H = [prim(cross(p,q)) for p,q in combinations(pts,2)]
    assert len(set(H)) == 15
    vertices = {prim(cross(p,q)) for p,q in combinations(H,2)}
    flats, chambers = [], set()
    for v in vertices:
        incident = [i for i,h in enumerate(H) if dot(v,h)==0]
        flats.append(sum(1<<i for i in incident))
        for i in incident:
            d = cross(v,H[i])
            for s,e in product((-1,1),repeat=2):
                # Sign of h.(v + epsilon*s*d + epsilon^2*e*H[i]).
                m = sum(1<<j for j,h in enumerate(H)
                        if (dot(h,v) or s*dot(h,d) or e*dot(h,H[i])) > 0)
                chambers.update((m,32767^m))
    assert len(chambers) == 2+2*sum(f.bit_count()-1 for f in flats)
    return flats, chambers

def partition(M,u,lines,a,b):
    # A parity edge is equality on a flat through u, inequality on a
    # two-element flat away from u. Check the longer flats after coloring.
    adj = {v:[] for v in bits(M^u)}
    long = []
    for f in lines:
        if f&u:
            v,*others = bits(f^u)
            parity = 0
        elif f.bit_count()==2:
            v,*others = bits(f)
            parity = 1
        else:
            long.append(f)
            continue
        for w in others:
            adj[v].append((w,parity))
            adj[w].append((v,parity))
    colors, parts = {}, []
    for root in adj:
        if root in colors:
            continue
        pair = [0,0]
        colors[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            c = colors[v]
            pair[c] |= v
            for w,p in adj[v]:
                k = c^p
                if w not in colors:
                    colors[w] = k
                    stack.append(w)
                elif colors[w]!=k:
                    return None
        parts.append(pair)
    for flips in product((0,1),repeat=len(parts)-1):
        R = sum(pair[e] for pair,e in zip(parts,(0,)+flips))
        if R.bit_count() not in (a,b):
            continue
        if all((f&R).bit_count() in (1,f.bit_count()-1) for f in long):
            return (R,M^u^R)
    return None

def lattice(T):
    T = sorted(T,key=lambda x:(x.bit_count(),x))
    up = [sum(1<<j for j,y in enumerate(T) if x&y==x) for x in T]
    for i,A in enumerate(up):
        for j in range(i):
            C = A&up[j]
            k = (C&-C).bit_length()-1
            if C != up[k]:
                return False
    return True  # finite, with bottom and all binary joins

def experiment(name,points):
    flats,topes = geometry(points)
    stats = Counter()
    failures = []
    example = None
    for n in range(8,13):
        for E in combinations(range(15),n):
            M = sum(1<<i for i in E)
            lines = [g for f in flats if (g:=f&M).bit_count()>=2]
            s = sum(f.bit_count()-1 for f in lines)
            # chi=(t-1)(t-a)(t-b) implies a+b=n-1, ab=s-(n-1).
            D = (n-1)**2 - 4*(s-n+1)
            if D<0 or isqrt(D)**2!=D:
                continue
            a = (n-1-isqrt(D))//2
            b = n-1-a
            if a<=0:
                continue
            Q = tuple(min(k,a,b,n-1-k)+1 for k in range(n))
            seed = None
            for u in bits(M):
                pi = partition(M,u,lines,a,b)
                if pi is None:
                    continue
                if seed is None:
                    seed = sorted({x&M for x in topes})
                    assert len(seed)==2+2*s==2*sum(Q)
                    known = {}
                    stats[n,"seed"] += 1
                stats[n,"choice"] += 1
                side = [x for x in seed if not x&u]
                balanced = 0
                for B in side:  # antipodes give identical separation masks
                    h = [0]*n
                    for x in side:
                        h[(x^B).bit_count()] += 1
                    if tuple(h)!=Q:
                        continue
                    balanced += 1
                    if B not in known:
                        known[B] = lattice(x^B for x in seed)
                    if known[B]:
                        stats[n,"pass"] += 1
                        if example is None:
                            example = (M,u,pi,B,Q,len(seed))
                        break
                else:
                    failures.append((M,u,pi,balanced))
    print(name, "full flat sizes",sorted(Counter(f.bit_count() for f in flats).items()),
          "n:(nice seeds, singleton choices, passing choices)",
          {n:tuple(stats[n,k] for k in ("seed","choice","pass")) for n in range(8,13)},
          "failures",len(failures),failures[:4],"sample",example,flush=True)

for name,pts in [
    ("generic convex",[(i,i*i) for i in (0,1,3,7,16,37)]),
    ("affinely regular",[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]),
    ("consecutive parabola",[(i,i*i) for i in range(6)])
]:
    experiment(name,pts)
```
