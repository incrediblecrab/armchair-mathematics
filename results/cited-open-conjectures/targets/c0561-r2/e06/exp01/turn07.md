```python
from itertools import combinations
from functools import reduce
from math import comb, gcd
from collections import Counter
import numpy as np
from scipy.spatial import ConvexHull

# Unrestricted rank-count certificates for the missing-trace roots.
# Count the doubly represented complementary pairs separately: their
# four-point sides form an intersecting family, and must avoid BOTH a
# missing trace and its complement. No symmetry is imposed on B.
N = 511
layers = [[x for x in range(512) if x.bit_count() == k] for k in range(10)]
weights = (252,224,189,144,84)

def sub(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1)&x

up = []
for k in range(5):
    sh, tab = set(), [0]
    for x in layers[9-k]:  # colex lower shadow of complementary sets
        sh.update(x^(1<<i) for i in range(9) if x>>i&1)
        tab.append(len(sh))
    up.append(tab)

d = {0:0}
for k in range(4):
    nd = {}
    for size,occupied in d.items():
        for j in range(len(layers[k])-occupied+1):
            v = up[k][occupied+j]
            nd[size+j] = min(nd.get(size+j,1000),v)
    d = nd
# Rows: number of members of ranks <4, number of fours, four-shadow size.
P = np.array([(l,b,v+b) for l,v in d.items() for b in range(127-v) if l+b],
             dtype=np.int64)
u4 = np.array(up[4],dtype=np.int64)

def double_cap(q,r):
    cells = (r,q^r,N^q)
    dom = [x for x in layers[4] if x&q not in (r,q^r)]
    def dominates(y,x):
        # y obtainable from x by left-shifts within the three cells.
        for c in cells:
            yy,xx = y&c,x&c
            if yy.bit_count()!=xx.bit_count():
                return False
            while xx:
                if yy&-yy > xx&-xx:
                    return False
                yy &= yy-1
                xx &= xx-1
        return True
    down = {x:[y for y in dom if dominates(y,x)] for x in dom}
    # Ordinary within-cell shifts preserve uniformity, size, intersection,
    # and admissibility. In a fully shifted intersecting family, all of
    # down[x] must occur whenever x occurs.
    def compatible(x,y):
        return all(a&b for a in down[x] for b in down[y])
    vs = [x for x in dom if compatible(x,x)]
    adj = [sum(1<<j for j,y in enumerate(vs) if y!=x and compatible(x,y))
           for x in vs]
    # Conversely every clique is intersecting, so this maximum is exact.
    best, witness, nodes = 0,0,0
    def expand(cand,chosen,n):
        nonlocal best,witness,nodes
        nodes += 1
        if n>best:
            best,witness = n,chosen
        vsort,colors = [],[]
        color = 0
        left = cand
        while left:
            color += 1
            rest = left
            while rest:
                b = rest&-rest
                j = b.bit_length()-1
                vsort.append(j)
                colors.append(color)
                left ^= b
                rest &= ~b & ~adj[j]
        for j,c in zip(reversed(vsort),reversed(colors)):
            if n+c<=best:
                return
            b = 1<<j
            expand(cand&adj[j],chosen|b,n+1)
            cand ^= b
    expand((1<<len(vs))-1,0,0)
    I = [x for j,x in enumerate(vs) if witness>>j&1]
    assert len(I)==best and all(x&y for x in I for y in I)
    assert all((x&q)!=r and ((N^x)&q)!=r for x in I)
    return best,nodes

def rank_hull(q,r):
    # Convex hull of (n_<=3,n_4,n_5,n_>=6) for the trace-avoiding domain.
    # Average the indicators of ANY antichain on each cell-count profile.
    # Their sums on profile chains are <=1: every profile chain lifts to
    # a chain of labeled sets. The chain polytope is the convex hull of
    # antichain indicators, so every valid rank vector belongs to this hull.
    cells = (r,q^r,N^q)
    m = [c.bit_count() for c in cells]
    mult = Counter(tuple((x&c).bit_count() for c in cells)
                   for x in range(512) if x&q!=r)
    prof = sorted(mult)
    later = []
    terms = []
    for j,f in enumerate(prof):
        later.append(sum(1<<i for i,g in enumerate(prof) if i>j and
                         not all(a<=b for a,b in zip(f,g)) and
                         not all(a>=b for a,b in zip(f,g))))
        k = sum(f)
        terms.append((0 if k<=3 else 1 if k==4 else 2 if k==5 else 3,mult[f]))
    points = set()
    cur = [0]*4
    def walk(avail):
        points.add(tuple(cur))
        while avail:
            b = avail&-avail
            avail ^= b
            j = b.bit_length()-1
            t,v = terms[j]
            cur[t] += v
            walk(avail&later[j])
            cur[t] -= v
    walk((1<<len(prof))-1)
    X = np.array(sorted(points),dtype=np.int64)
    hull = ConvexHull(X)
    facets = set()
    for simplex,eq in zip(hull.simplices,hull.equations):
        mat = X[simplex[1:]]-X[simplex[0]]
        v = tuple((-1)**i * int(round(np.linalg.det(np.delete(mat,i,axis=1))))
                  for i in range(4))
        g = reduce(gcd,map(abs,v))
        if not g:
            continue
        v = tuple(t//g for t in v)
        if np.dot(v,eq[:4])<0:
            v = tuple(-t for t in v)
        # Recompute the exact support value on ALL histogram vertices;
        # floating point proposes directions but proves no inequality.
        b = int((X@v).max())
        if max(v)>0:
            facets.add((*v,b))
    return sorted(facets),len(X)

# Only large sizes can be tight for modest four-set deficits. For sizes
# below 90 use the unconditional upper bound t<=126-m. The preceding
# dense search excludes size >=115 for a failure. Both rank halves must
# be nonempty since there is an exceptional shattered four-set.
def upper_by_size(facets,pcap):
    max_t = np.full(115,-1,dtype=np.int64)
    max_t[:90] = 126
    h,c,z = P.T
    for l,b,v in P:
        size = l+b+h+c
        ok = ((90<=size)&(size<=114)&(z+u4[v]<=126)&(v+u4[z]<=126))
        ids = np.flatnonzero(ok)
        for A,B,C,D,E in facets:
            ids = ids[C*c[ids]+D*h[ids] <= E-A*l-B*b]
            if not len(ids):
                break
        if len(ids):
            p = np.minimum(np.minimum(b,c[ids]),pcap)
            np.maximum.at(max_t,size[ids],126-b-c[ids]+p)
    return max_t

for k in range(1,5):
    Q = (1<<k)-1
    for a in range(k//2+1):
        R = (1<<a)-1
        cap,nodes = double_cap(Q,R)
        facets,npts = rank_hull(Q,R)
        tcaps = upper_by_size(facets,cap)
        survivors = []
        last_safe = None
        for m in range(comb(9-k,4-k),126):
            # Here k is the SMALLEST size of an unshattered probe.
            # The exceptional shattered four-set supplies C(4,i) distinct
            # shattered i-sets. Every missing i-set forces its entire
            # upper four-shadow to be missing.
            loss = 84*m
            for i in range(k,4):
                allowed_deficit = 0
                for n in range(comb(9,i)-comb(4,i)+1):
                    z = n
                    for j in range(i,4):
                        z = up[j][z]
                    if z<=m:
                        allowed_deficit = n
                loss += weights[i]*allowed_deficit
            sizes = np.flatnonzero(tcaps>=0)
            bounds = 31752-loss-252*sizes-42*np.minimum(tcaps[sizes],126-m)
            ok = sizes[bounds<0]
            if len(ok):
                survivors.append((m,int(ok.min()),int(ok.max()),int(bounds.min())))
                break
            last_safe = (m,int(bounds.min()))
        print("smallest missing probe,trace size",(k,a),
              "exact double-pair cap,clique nodes",cap,nodes,
              "rank-hull vertices tested,integer directions",npts,len(facets),
              "max 6|B|+t before charging missing probes",
              max(6*s+t for s,t in enumerate(tcaps) if t>=0),
              "last excluded (missing fours,slack lower bound)",last_safe,
              "first not excluded (missing fours,size range,slack lower bound)",survivors,
              flush=True)
```
