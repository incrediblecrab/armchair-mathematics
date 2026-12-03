```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, gcd

D = ((0,0,0), (1,0,0), (0,1,0), (0,0,1))
U = ((1,0,0), (0,1,0), (0,0,1), (1,1,1),
     (1,1,0), (1,0,1), (0,1,1))
edges = list(combinations(range(4), 2))
scales = (1,2,4)

def sub(a,b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2])

def add(a,b):
    return (a[0]+b[0], a[1]+b[1], a[2]+b[2])

def dot(a,b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]

def cross(a,b):
    x,y,z = a
    i,j,k = b
    return (y*k-z*j, z*i-x*k, x*j-y*i)

def primitive(a):
    g = gcd(*a)
    if next(x for x in a if x) < 0:
        g = -g
    return tuple(x//g for x in a)

def m(S,u):
    return len({dot(p,u) for p in S})

radii = [tuple(t*x for x in sub(D[j],D[i]))
         for i,j in edges for t in scales]
actions = [[3*edges.index(tuple(sorted((perm[i],perm[j])))) + s
            for i,j in edges for s in range(3)]
           for perm in permutations(range(4))]

def masks(k):
    seen = set()
    for I in combinations(range(18), k):
        code = sum(1 << i for i in I)
        if code not in seen:
            orbit = {sum(1 << a[i] for i in I) for a in actions}
            assert seen.isdisjoint(orbit)
            seen.update(orbit)
            yield I, len(orbit)
    assert len(seen) == comb(18,k)

def line_witness(S,d,n,num_dirs):
    # The pencil v+j*w has at most one forbidden j per other secant.
    v = cross(d, (1,0,0) if d[1] or d[2] else (0,1,0))
    w = cross(d,v)
    for j in range(num_dirs+1):
        u = tuple(a+j*b for a,b in zip(v,w))
        if m(S,u) == n:
            return primitive(u)
    raise AssertionError("no generic normal in pencil")

for k in (4,5,6):
    rep, labeled = Counter(), Counter()
    best = None
    odd_m_hist = Counter()
    for I,weight in masks(k):
        def count(key):
            rep[key] += 1
            labeled[key] += weight
        count("masks")
        B = tuple(tuple(sign*x for x in radii[i]) for i in I for sign in (-1,1))
        forbidden = {sub(p,b) for p in D for b in B}
        L = [{dot(b,u) for b in B} for u in U]
        onehit = [{-a for a in levels} ^ {1-a for a in levels} for levels in L]
        odd = [bool(len(levels)%2) for levels in L]
        assert odd == [0 in levels for levels in L]
        constrained = sorted((i for i in range(4) if odd[i]),
                             key=lambda i:(len(onehit[i]),i))
        assert len(constrained) >= 3
        ids = constrained[:3]
        missing, = set(range(4))-set(ids)
        for t in product(*(sorted(onehit[i]) for i in ids)):
            h = [0]*4
            for i,x in zip(ids,t):
                h[i] = x
            h[missing] = sum(h[:3]) if missing == 3 else h[3]-sum(h[:3])
            if (h[missing] in onehit[missing]) != odd[missing]:
                continue
            count("pass_four")
            x,y,z = c = tuple(h[:3])
            if any((v in onehit[i]) != odd[i]
                   for i,v in enumerate((x+y,x+z,y+z),4)):
                continue
            count("pass_seven")
            if c in forbidden:
                continue
            count("pass_seven_disjoint")
            S = D + tuple(add(c,b) for b in B)
            assert len(set(S)) == 4+2*k and all(m(S,u)%2 == 0 for u in U)

            dirs = Counter(primitive(sub(p,q)) for p,q in combinations(S,2))
            lines = {d:len({cross(p,d) for p in S}) for d in dirs}
            bad = [d for d,n in lines.items() if n%2]
            singles = sum(r == 1 for r in dirs.values())
            if not singles:
                count("no_singleton_secant")
            if bad:
                d = min(bad, key=lambda a:(-lines[a],a))
                u = line_witness(S,d,lines[d],len(dirs))
                assert m(S,u) == lines[d] and m(S,u)%2
                odd_m_hist[m(S,u)] += weight
                record = (len(bad), singles, I, c, d, u, m(S,u))
                if best is None or record < best:
                    best = record
                continue

            count("line_all_even")
            normals = {primitive(cross(d,e)) for d,e in combinations(dirs,2)}
            mh = Counter(m(S,u) for u in normals)
            if any(n%2 for n in mh):
                count("fails_exceptional_normal")
                continue
            count("counterexamples")
            print("COUNTEREXAMPLE:", S, "mask:", I, "translation:", c,
                  "N:", len(S), "line histogram:", dict(Counter(lines.values())),
                  "cross-normal histogram:", dict(sorted(mh.items())), flush=True)

    keys = ("masks","pass_four","pass_seven","pass_seven_disjoint",
            "no_singleton_secant","line_all_even","fails_exceptional_normal",
            "counterexamples")
    print("pairs =", k, "(representative count, orbit-weighted count):",
          {s:(rep[s],labeled[s]) for s in keys}, flush=True)
    print("weighted odd projection witness histogram:", dict(sorted(odd_m_hist.items())))
    print("fewest odd line directions: (#odd, #singleton, mask, c, d, u, m):",
          best, flush=True)
```
