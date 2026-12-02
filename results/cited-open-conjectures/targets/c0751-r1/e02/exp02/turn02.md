```python
from itertools import combinations, permutations
from collections import Counter
from math import gcd

def prim(v):
    g = gcd(*v)
    if next(t for t in v if t) < 0:
        g = -g
    return tuple(t // g for t in v)

def dot4(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2] + u[3]*v[3]

def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])

ij = list(combinations(range(4), 2))
def join2(p, q):
    return tuple(p[i]*q[j]-p[j]*q[i] for i,j in ij)

def join3(L, x):
    a,b,c,d,e,f = L
    i,j,k,l = x
    return (d*l-e*k+f*j, -b*l+c*k-f*i, a*l-c*j+e*i, -a*k+b*j-d*i)

def intersect(p, v, q, w):
    # Standard affine coordinates; include intersections at the original infinity.
    n = cross(v,w)
    if not any(n):
        return prim((*v,0))
    r = tuple(q[i]-p[i] for i in range(3))
    if sum(a*b for a,b in zip(r,n)):
        return None
    j = next(i for i in range(3) if n[i])
    den, num = n[j], cross(r,w)[j]
    return prim(tuple(den*p[i]+num*v[i] for i in range(3)) + (den,))

def advance(states, hits, kept):
    # Each state is the exact span of points that H must contain.
    # A rank-three state specifies one H; lower ranks represent all extensions.
    out = set()
    for rank,B in states:
        if rank == 3:
            if any(dot4(B,x) == 0 for x in hits):
                out.add((rank,B))
        elif rank == 0:
            out.update((1,x) for x in hits)
        else:
            join = join2 if rank == 1 else join3
            children = set()
            for x in hits:
                z = join(B,x)
                if not any(z):
                    out.add((rank,B))
                    break
                children.add(prim(z))
            else:
                out.update((rank+1,z) for z in children)
    return {(r,B) for r,B in out if
            r == 1 or
            (r == 2 and all(any(join3(B,p)) for p in kept)) or
            (r == 3 and all(dot4(B,p) for p in kept))}

for k, ds in [(3,(0,2)), (4,(1,))]:
    P = [(a,b,c,k-a-b-c) for a in range(k+1) for b in range(k+1-a)
         for c in range(k+1-a-b)]
    # Invertible projective coordinates on the original lattice:
    # [a:b:c:d] -> [a:b:c:(a+b+c+d)/k].
    A = [p[:3]+(1,) for p in P]
    n = len(P)
    idx = {p:i for i,p in enumerate(P)}
    actions = [[idx[tuple(p[i] for i in perm)] for p in P]
               for perm in permutations(range(4))]
    lines = {}
    for i,j in combinations(range(n),2):
        L = prim(join2(A[i],A[j]))
        if L not in lines:
            lines[L] = [i,j,0]
        lines[L][2] |= (1<<i) | (1<<j)
    keys = list(lines)
    data = list(lines.values())
    pv = [(A[i][:3], tuple(A[j][t]-A[i][t] for t in range(3))) for i,j,_ in data]
    adjacent = [[] for _ in data]
    for i,j in combinations(range(len(data)),2):
        x = intersect(*pv[i],*pv[j])
        if x is not None:
            assert not any(join3(keys[i],x)) and not any(join3(keys[j],x))
            adjacent[i].append((j,x))
            adjacent[j].append((i,x))

    for d in ds:
        rows, remaining = [], []
        for D in combinations(range(n),d):
            orbit = {tuple(sorted(act[i] for i in D)) for act in actions}
            if D != min(orbit):
                continue
            kept = frozenset(A[i] for i in range(n) if i not in D)
            mask = sum(1<<i for i in range(n) if i not in D)
            sizes = [(M & mask).bit_count() for _,_,M in data]
            constraints = []
            for i,s in enumerate(sizes):
                if s == 2:
                    # An ordinary secant can avoid being singly determined only
                    # if H contains one of these intersections with another secant.
                    hits = {x for j,x in adjacent[i] if sizes[j] >= 2 and x not in kept}
                    endpoints = tuple(j for j in range(n) if (data[i][2] & mask) >> j & 1)
                    constraints.append((len(hits),endpoints,tuple(sorted(hits))))
            constraints.sort()
            states = {(0,())}
            trace = []
            for nh,ends,hits in constraints:
                states = advance(states,hits,kept)
                trace.append((ends,nh,len(states)))
                if not states:
                    break
            rows.append((D,len(orbit),len(constraints),len(trace),
                         max(t[2] for t in trace),len(states)))
            if states:
                remaining.append((D,dict(Counter(r for r,_ in states))))
            if not D:
                print("full k=3 obstruction (endpoint indices, rescue points, surviving spans):",trace)
        print("k,d =",k,d,"; point indices are lexicographic in (a,b,c,d)")
        print("rows: (deleted indices, orbit size, ordinary lines, constraints used, peak spans, final spans)")
        for row in rows:
            print(row)
        print("labelled deletion sets covered:",sum(row[1] for row in rows),
              "; unrestricted real-chart survivors:",remaining)
```
