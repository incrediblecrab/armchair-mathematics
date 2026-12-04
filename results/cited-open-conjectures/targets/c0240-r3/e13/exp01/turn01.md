```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm, prod
import time

# Coordinates are three circle variables and a constant in (1/m) Z/Z.
# The first two listed points are always the distinguished edge 0, delta.
templates = [
    ("4+1+1", 1, [(0,0,0,0),(1,0,0,0),(2,0,0,0),(3,0,0,0),(0,1,0,0),(0,0,1,0)]),
    ("3+2+1", 1, [(0,0,0,0),(1,0,0,0),(2,0,0,0),(0,1,0,0),(1,1,0,0),(0,0,1,0)]),
    ("2+2+2", 1, [(0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,0,0),(0,0,1,0),(1,0,1,0)]),
    ("two 2-cycles", 2, [(0,0,0,0),(0,0,0,1),(1,0,0,0),(1,0,0,1),(0,1,0,0),(0,0,1,0)]),
    ("3-cycle", 3, [(0,0,0,0),(0,0,0,1),(0,0,0,2),(1,0,0,0),(0,1,0,0),(0,0,1,0)]),
]
I = ((1,0,0),(0,1,0),(0,0,1))
trip = list(combinations_with_replacement(range(6), 3))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def canon(v):
    return v if next(x for x in v if x)>0 else tuple(-x for x in v)
def bez(a,b):
    if b == 0:
        return (1 if a>=0 else -1), 0
    x,y = bez(b,a%b)
    return y,x-(a//b)*y

@lru_cache(None)
def basis(p):
    x,y,z = p
    g = gcd(x,y)
    if not g:
        assert z == 1
        return I[2],I[0],I[1]
    u,v = bez(x,y)
    s,t = bez(g,z)
    A,B,C = (u*s,v*s,t),(-y//g,x//g,0),(-z*u,-z*v,g)
    assert (dot(p,A),dot(p,B),dot(p,C)) == (1,0,0)
    return A,B,C

def realize(D,m,origin,dirs):
    r = [(dot(d[:3],origin)+Q(d[3],m))%1 for d in D]
    h = lcm(*(x.denominator for x in r))
    f = [0]*6
    scale = 1
    for v in dirs:
        col = [dot(d[:3],v) for d in D]
        lo,hi = min(col),max(col)
        f = [x+scale*(y-lo) for x,y in zip(f,col)]
        scale *= 3*(hi-lo)+1
    # Mixed radix separates all free triple sums. The two cyclic factors
    # have coprime orders, so torsion equalities are preserved exactly too.
    p = h*scale+1
    n = h*p
    a = [(int(x*h)*p+y*h)%n for x,y in zip(r,f)]
    return n,tuple((x-a[0])%n for x in a)

def search(n,D):
    delta = D[1]
    blocks = [tuple((x-a)%n for x in D) for a in D if (a+delta)%n in D]
    assert len(blocks)>=3
    X = sorted(set().union(*blocks))
    shifts = sorted({(x-a)%n for x in X for a in D})
    ix = {x:i for i,x in enumerate(X)}
    it = {t:i for i,t in enumerate(shifts)}
    S = {x:sum(1<<it[(x-a)%n] for a in D) for x in X}
    full = (1<<len(shifts))-1
    holes = {}
    for block in blocks:
        sub = [(0,full)]
        for x in block:
            sub += [(h|1<<ix[x],w&S[x]) for h,w in sub]
        for h,w in sub:
            if w.bit_count()>=3:
                holes[h]=w
    weight = Counter(holes.values())
    if len(holes)<=64:
        return len(holes), None, False
    # Weighted coloring bound: one clique vertex per class of disjoint masks.
    def decide(P,k):
        if k<=0:
            return []
        rem = {w:weight[w] for w in P}
        used = 0
        while rem:
            u = 0
            c = []
            for w in rem:
                if not (w&u):
                    c.append(w)
                    u |= w
            v = min(rem[w] for w in c)
            if used+v >= k:
                break
            used += v
            for w in c:
                rem[w]-=v
                if not rem[w]:
                    del rem[w]
        if not rem:
            return None
        avail = list(P)
        for w in reversed(list(rem)):
            avail.remove(w)
            hit = decide([s for s in avail if s&w], k-weight[w])
            if hit is not None:
                return [w]+hit
        return None
    hit = decide(sorted(weight, key=lambda w:(w.bit_count(),-weight[w],w)),65)
    if hit is None:
        return len(holes), None, True
    keep = set(hit)
    H = [tuple(x for j,x in enumerate(X) if h>>j&1) for h,w in holes.items() if w in keep][:65]
    assert len(H)==65 and len(set(H))==65
    for i,A in enumerate(H):
        for B in H[i:]:
            K = set(A)|set(B)
            if K:
                x = min(K)
                assert any(all((y-x+a)%n in D for y in K) for a in D)
    return len(holes),H,True

def experiment(name,m,D):
    sums = [tuple(D[i][t]+D[j][t]+D[k][t] for t in range(4)) for i,j,k in trip]
    planes = set()
    raw = set()
    for a,b in combinations(sums,2):
        v = tuple(a[i]-b[i] for i in range(3))
        if not any(v):
            continue
        c = b[3]-a[3]
        if canon(v)!=v:
            v,c = canon(v),-c
        raw.add(v)
        g = gcd(*v)
        p = tuple(x//g for x in v)
        for j in range(g):
            planes.add((p,Q(c+m*j,m*g)%1))
    planes = sorted(planes)
    orders = set()
    for a,b,c in combinations(raw,3):
        det = abs(a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]))
        if det:
            orders.add(m*det)
    possible = [n for n in range(6,max(orders)+1) if n%m==0 and any(d%n==0 for d in orders)]
    print(name, "circle hyperplanes",len(planes),"rank-3 possible orders",possible,flush=True)
    stats = Counter()
    seen = set()
    peak = {}
    def check(origin,dirs):
        dim = len(dirs)
        stats[dim,"layers"]+=1
        n,a = realize(D,m,origin,dirs)
        if len(set(a))!=6:
            stats[dim,"collision"]+=1
            return
        labels = {}
        pat = bytes(labels.setdefault(s,len(labels)) for i,j,k in trip for s in [(a[i]+a[j]+a[k])%n])
        if pat in seen:
            return
        seen.add(pat)
        stats[dim,"patterns"]+=1
        rawcount,H,branched = search(n,a)
        stats[dim,"over64eligible"]+=branched
        if dim not in peak or rawcount>peak[dim][0]:
            peak[dim]=(rawcount,n,a)
        if H is not None:
            print("VERIFIED HIT",n,a,H,flush=True)
            raise SystemExit
    check((0,0,0),I)
    lines = set()
    for i,(p,c) in enumerate(planes):
        A,B,C = basis(p)
        base = tuple(x*c for x in A)
        check(base,(B,C))
        for q,e in planes[:i]:
            u,v = dot(q,B),dot(q,C)
            g = gcd(u,v)
            if not g:
                continue
            s,t = bez(u,v)
            z = tuple(s*b+t*d for b,d in zip(B,C))
            w = canon(tuple((v*b-u*d)//g for b,d in zip(B,C)))
            _,L,R = basis(w)
            off = e-dot(q,base)
            for j in range(g):
                f = (off+j)/g
                pt = tuple((b+f*d)%1 for b,d in zip(base,z))
                key = (w,dot(L,pt)%1,dot(R,pt)%1)
                if key not in lines:
                    lines.add(key)
                    check(pt,(w,))
    print(name,"positive-dimensional strata",
          {d:{k:stats[d,k] for k in ("layers","collision","patterns","over64eligible")} for d in (3,2,1)},
          "max eligible and representative",peak,flush=True)

for name,m,D in templates:
    experiment(name,m,D)
```
