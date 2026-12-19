```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

n = 7
start = time.monotonic()

def lr(a, b, c, cap=2):
    if sum(a) + sum(b) != sum(c) or any(x > y for x, y in zip(a, c)):
        return 0
    cells = [(i, j) for i in range(len(c)) for j in range(c[i]-1, a[i]-1, -1)]
    used = [0]*len(b)
    tab = {}
    def go(t, limit):
        if t == len(cells):
            return 1
        i, j = cells[t]
        lo = tab.get((i-1, j), -1) + 1
        hi = min(i, tab.get((i, j+1), len(b)-1))
        count = 0
        for k in range(lo, hi+1):
            if used[k] == b[k] or (k and used[k] == used[k-1]):
                continue
            used[k] += 1
            tab[i, j] = k
            count += go(t+1, limit-count)
            del tab[i, j]
            used[k] -= 1
            if count == limit:
                break
        return count
    return go(0, cap)

assert lr((3,3,1,0,0), (4,3,2,1,0), (6,4,4,2,1), 10) == 4

# Symmetric boundary convention: three last-part-zero weights a,b,g;
# c_i = t-g_{8-i}, 7t = |a|+|b|+|g|. Coordinates are successive gaps.
def horns():
    rows = []
    for r in range(1, n):
        sets = list(combinations(range(n), r))
        part = {I: tuple(reversed([u-i for i,u in enumerate(I)])) for I in sets}
        coef = {I: tuple(n*sum(u < k for u in I)-r*k for k in range(1,n))
                for I in sets}
        for I,J in product(sets, repeat=2):
            for K in sets:
                if lr(part[I], part[J], part[K]) == 1:
                    T = tuple(n-1-u for u in reversed(K))
                    rows.append(coef[I]+coef[J]+coef[T])
    return np.array(rows, dtype=np.int16)

F = horns()
size = np.tile(np.arange(1,n), 3)
def weights(g):
    a,b,h = [tuple(np.cumsum(np.append(row,0)[::-1])[::-1].tolist())
             for row in np.asarray(g).reshape(3,n-1)]
    total = sum(a)+sum(b)+sum(h)
    assert total % n == 0
    return a,b,tuple(total//n-v for v in reversed(h))

sites = [(u,v) for u in range(n+1) for v in range(n+1-u)]
ix = {p:i for i,p in enumerate(sites)}
inside = [i for i,(u,v) in enumerate(sites) if min(u,v,n-u-v)>0]
rh = []
for (du,dv),(eu,ev) in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for u,v in sites:
        Q = [(u+du,v+dv),(u+eu,v+ev),(u,v),(u+du+eu,v+dv+ev)]
        if all(p in ix for p in Q):
            rh.append([ix[p] for p in Q])
rh = np.array(rh)
assert len(rh) == 3*n*(n-1)//2

def slacks(h):
    return h[rh[:,0]]+h[rh[:,1]]-h[rh[:,2]]-h[rh[:,3]]

def contracted(a,b,c):
    # Parallel edge slopes interlace. Over a constant boundary run every
    # parallel edge in its inward equilateral triangle has that same slope.
    adj = [[] for _ in sites]
    boundary = {}
    for w,(u,v),(du,dv),(eu,ev),initial in [
        (a,(0,0),(1,0),(0,1),0), (c,(0,0),(0,1),(1,0),0),
        (b,(n,0),(-1,1),(-1,0),sum(a))]:
        for j,z in enumerate([0]+np.cumsum(w).tolist()):
            p = ix[u+j*du,v+j*dv]
            assert boundary.get(p,initial+z) == initial+z
            boundary[p] = initial+z
        j = 0
        while j<n:
            k = j+1
            while k<n and w[k]==w[j]:
                k += 1
            for l in range(1,k-j):
                for i in range(j,k-l):
                    x,y = u+i*du+l*eu,v+i*dv+l*ev
                    p,q = ix[x,y],ix[x+du,y+dv]
                    adj[p].append((q,w[j]))
                    adj[q].append((p,-w[j]))
            j = k
    off = [None]*len(sites)
    label = [-1]*len(sites)
    d = 0
    for p in list(boundary)+list(range(len(sites))):
        if off[p] is not None:
            continue
        fixed = p in boundary
        off[p] = boundary.get(p,0)
        todo = [p]
        while todo:
            i = todo.pop()
            label[i] = -1 if fixed else d
            assert i not in boundary or off[i] == boundary[i]
            for j,diff in adj[i]:
                z = off[i]+diff
                if off[j] is None:
                    off[j] = z
                    todo.append(j)
                else:
                    assert off[j] == z
        d += int(not fixed)
    C = np.array(off,dtype=np.int64)
    U = (np.array(label)[:,None] == np.arange(d)).astype(np.int64)
    return C,U

@lru_cache(maxsize=1024)
def bases(normals):
    A = np.array(normals,dtype=np.int64)
    d = A.shape[1]
    inds = np.array(list(combinations(range(len(A)),d)))
    rows = A[inds]
    if d == 3:
        x,y,z = rows.transpose(1,0,2)
        adj = np.stack((np.cross(y,z),np.cross(z,x),np.cross(x,y)),axis=1)
    else:
        assert d == 2
        x,y = rows.transpose(1,0,2)
        adj = np.stack((np.stack((y[:,1],-y[:,0]),axis=1),
                        np.stack((-x[:,1],x[:,0]),axis=1)),axis=1)
    det = (rows[:,0,:]*adj[:,0,:]).sum(axis=1)
    ok = det != 0
    return inds[ok], adj[ok]*np.sign(det[ok])[:,None,None], abs(det[ok])

def fiber(w, cap=4):
    C,U = contracted(*w)
    A0,B0 = slacks(U),slacks(C)
    d = U.shape[1]
    assert d in (2,3), (w,d)
    A,index = np.unique(A0,axis=0,return_inverse=True)
    B = np.full(len(A),10**8,dtype=np.int64)
    np.minimum.at(B,index.ravel(),B0)
    inds,adj,den = bases(tuple(map(tuple,A.tolist())))
    num = (-B[inds,None]*adj).sum(axis=1)
    keep = (num @ A.T + den[:,None]*B >= 0).all(axis=1)
    num,den = num[keep],den[keep]
    assert len(den)
    # Exact LP: vertices are intersections of independent tight planes.
    directions = num*den[0]-num[0]*den[:,None]
    chosen = [0]
    for i,x in enumerate(directions):
        if not x.any():
            continue
        if len(chosen)==1:
            chosen.append(i)
        elif len(chosen)==2:
            y = directions[chosen[1]]
            if d==2:
                independent = x[0]*y[1] != x[1]*y[0]
            else:
                independent = np.cross(x,y).any()
            if independent:
                chosen.append(i)
        elif np.dot(x,np.cross(directions[chosen[1]],directions[chosen[2]])) != 0:
            chosen.append(i)
        if len(chosen)==d+1:
            break
    lo = (-((-num)//den[:,None])).min(axis=0)
    hi = (num//den[:,None]).max(axis=0)
    points = []
    interiors = []
    moving = (num @ A.T + den[:,None]*B > 0).any(axis=0)
    for v in product(*(range(i,j+1) for i,j in zip(lo,hi))):
        s = A@v+B
        if min(s)<0:
            continue
        h = C+U@v
        assert min(slacks(h))>=0
        points.append(tuple(h[inside].tolist()))
        if (s[moving]>0).all():
            interiors.append(points[-1])
        if len(points)==cap:
            break
    verts = [(int(den[i]),tuple((den[i]*C+U@num[i])[inside].tolist())) for i in chosen]
    return len(chosen)-1,points,verts,interiors

def cost(mask):
    cuts = [0]+[k for k in range(1,n) if mask>>(k-1)&1]+[n]
    return sum((j-i)*(j-i-1)//2 for i,j in zip(cuts,cuts[1:]))
def dual(mask):
    return int(f'{mask:06b}'[::-1],2)
def faces(d):
    return [p for p in combinations_with_replacement(range(1,64),3)
            if sum(map(cost,p))==15-d and p<=tuple(sorted(map(dual,p)))]

def sieve(d,extra_bound,seconds):
    patterns = faces(d)
    stats = Counter()
    seed_examples = []
    translated = None
    hit = None
    hist = Counter()
    for pat in patterns:
        if time.monotonic()-start > seconds or hit is not None:
            break
        pos = [6*i+k for i,m in enumerate(pat) for k in range(6) if m>>k&1]
        Q = np.ascontiguousarray(F[:,pos])
        k = len(pos)
        anchors = []
        active = False
        for e in range(extra_bound+1):
            boosts = list(combinations_with_replacement(range(k),e))
            X = np.ones((k,len(boosts)),dtype=np.int16)
            for j,boost in enumerate(boosts):
                for i in boost:
                    X[i,j] += 1
            X = X[:,size[pos]@X % n == 0]
            if not X.size:
                continue
            S = Q@X
            for j in np.flatnonzero(S.min(axis=0)>0):
                x,s = X[:,j],S[:,j]
                stats['strict'] += 1
                active = True
                old = next((z for z in anchors if (x>=z[0]).all() and (s>=z[1]).all()),None)
                g = np.zeros(18,dtype=int)
                g[pos] = x
                w = weights(g)
                if old is not None:
                    stats['translated'] += 1
                    if translated is None:
                        translated = (old[2],w)
                    continue
                dim,pts,verts,inter = fiber(w)
                hist[dim,len(pts),bool(inter) if len(pts)<4 else None] += 1
                if len(pts)>=4:
                    anchors.append((x.copy(),s.copy(),w))
                    if len(seed_examples)<2:
                        seed_examples.append((pat,w,dim,pts))
                elif len(pts)==3 and (dim>=3 or (dim==2 and inter)):
                    assert lr(*w,cap=4)==3
                    hit = (pat,w,pts,verts,inter)
                    break
            if hit is not None:
                break
        stats['patterns_processed'] += 1
        stats['patterns_with_strict_sample'] += int(active)
    print('target',d,'extra gap budget',extra_bound,'patterns total',len(patterns),
          'stats',dict(stats),'exact LP dimension/capped base count/interior if count<4',dict(hist))
    print('seed examples (gap masks, lambda/mu/nu, exact dimension, first four integer hives):',seed_examples)
    print('first Horn-certified seed and translate:',translated)
    print('counterexample:',hit,flush=True)
    return hit

print('Horn inequalities:',len(F),'patterns by target:',{d:len(faces(d)) for d in (3,2)},flush=True)
hit = sieve(3,2,225)
if hit is None and time.monotonic()-start < 220:
    sieve(2,2,270)
```
