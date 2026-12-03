```python
from itertools import combinations
from functools import lru_cache, reduce
from collections import Counter
from math import gcd

# Splitting a chamber by an open ear gives two simple chambers. Conversely,
# 2-connectivity lets us add ears starting at the marked exterior cycle.
# A length-nine facial walk is simple here: any proper odd subwalk is too short.
def possible(h, r):
    return h >= 3 and h % 2 == r % 2 and h <= 7*r+2 and (r != 1 or h == 9)

def split(C, r, new, root=False):
    h = len(C)
    if r == 1:
        if h == 9:
            yield (C,), new
        return
    pairs = ((0,j) for j in range(1,4)) if root else combinations(range(h),2)
    for i,j in pairs:
        A, B = C[i:j+1], C[j:] + C[:i+1]
        for s in range(1,r):
            t = r-s
            for p in range(1, 1 + min(7*s+3-len(A),7*t+3-len(B))):
                if not (possible(len(A)-1+p,s) and possible(len(B)-1+p,t)):
                    continue
                P = tuple(range(new,new+p-1))
                for X,nx in split(A+P,s,new+p-1):
                    for Y,ny in split(B+P[::-1],t,nx):
                        yield X+Y,ny

def edge(u,v):
    return (u,v) if u<v else (v,u)

def darts(C):
    return tuple(zip(C,C[1:]+C[:1]))

def edges(C):
    return frozenset(edge(u,v) for u,v in darts(C))

C = tuple(range(6))
EC = edges(C)

def canonical(F):
    # Traverse faces from the exterior in each of its 12 rooted orientations.
    # A record is the four oriented nonagons in discovery order.
    best = None
    for flip in (False,True):
        T = tuple(f[::-1] for f in F) if flip else F
        lookup = {d:(k,i) for k,f in enumerate(T) for i,d in enumerate(darts(f))}
        outer = C[::-1] if flip else C
        for rot in range(6):
            H = outer[rot:]+outer[:rot]
            ids = {v:i for i,v in enumerate(H)}
            queue = list(darts(H))
            seen = set()
            record = []
            for d in queue:
                if d not in lookup:
                    continue
                k,i = lookup[d]
                if k in seen:
                    continue
                seen.add(k)
                f = T[k][i:]+T[k][:i]
                for v in f:
                    if v not in ids:
                        ids[v]=len(ids)
                record.append(tuple(ids[v] for v in f))
                queue.extend((v,u) for u,v in darts(f))
            assert len(record)==4 and len(ids)==18
            key = tuple(record)
            if best is None or key<best:
                best = key
    return best

def enumerate_disks():
    stats = Counter()
    disks = {}
    for F,n in split(C,4,6,True):
        stats["ear records"]+=1
        assert n==18
        E = list(map(edges,F))
        if len(EC.union(*E))!=21:
            continue
        stats["simple records"]+=1
        # Any odd cycle encloses one or three nonagons. Boundaries of odd
        # face subsets decompose into cycles, at least one of which is odd.
        if any(15-2*len(EC & e)<9 for e in E):
            continue
        stats["odd-girth records"]+=1
        K=canonical(F)
        if K not in disks:
            # A cut of length <=6 is one simple cycle: two cycles need >=8
            # edges. Only two of the four nonagons can fill a proper even disk.
            disks[K]=min(18-2*len(x&y) for x,y in combinations(E,2))<=6
    return stats,disks

def boundary_vertices():
    masks=tuple(m for m in range(64) if not (m & ((m>>1)|((m&1)<<5))))
    assert len(masks)==18
    cols=[(1,)+tuple(m>>j&1 for j in range(6)) for m in masks]+[(7,3,3,3,3,3,3)]
    @lru_cache(None)
    def det(J):
        if not J: return 1
        r=len(J)-1
        return sum((-1 if (r+i)%2 else 1)*cols[j][r]*det(J[:i]+J[i+1:])
                   for i,j in enumerate(J) if cols[j][r])
    vertices=set()
    for J in combinations(range(18),7):
        d=det(J)
        if not d: continue
        z=[0]*18
        for i,j in enumerate(J):
            v=det(J[:i]+J[i+1:]+(18,))*(-1 if i%2 else 1)
            if v*d<0: break
            z[j]=v if d>0 else -v
        else:
            d=abs(d)
            g=reduce(gcd,z,d)
            vertices.add((d//g,tuple(a//g for a in z)))
    for d,z in vertices:
        assert all(sum(a*col[i] for a,col in zip(z,cols))==d*cols[-1][i] for i in range(7))
    return masks,vertices

stats,disks=enumerate_disks()
masks,vertices=boundary_vertices()
print("root-normalized enumeration:",dict(stats))
print("embedded disks:",len(disks),"with proper reducible subdisk:",sum(disks.values()),
      "surviving:",len(disks)-sum(disks.values()))
print("boundary vertices by least denominator:",sorted(Counter(d for d,z in vertices).items()))
print("boundary vertices by support size:",sorted(Counter(sum(a>0 for a in z) for d,z in vertices).items()))
print("first surviving disk (outer 0..5; nonagons):",next((f for f in sorted(disks) if not disks[f]),None))
```
