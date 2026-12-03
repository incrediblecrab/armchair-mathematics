```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
import numpy as np

def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))

def sign(a):
    return a if a > (0, 0, 0) else tuple(-x for x in a)

def cross(a, b):
    x,y,z = a
    u,v,w = b
    return y*w-z*v, z*u-x*w, x*v-y*u

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def eg(a, b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,x,y = eg(b, a%b)
    return g,y,x-(a//b)*y

def frame(p):
    # Return coordinates in a unimodular frame: two in the saturated
    # plane, the third equal to p.x. Only the frame is saturated; the
    # actual kernel below is the original finite-index HNF.
    a,b,c = p
    if a == b == 0:
        assert c == 1
        return lambda r: r
    g,t,u = eg(a,b)
    one,m,l = eg(g,c)
    assert one == 1
    split = (m*t,m*u,l)
    def coord(r):
        f = dot(p,r)
        x,y,z = (v-f*w for v,w in zip(r,split))
        assert z % g == 0
        j = z//g
        i = (x+j*c*t)//(b//g) if b else -(y+j*c*u)//(a//g)
        assert (i*(b//g)-j*c*t,-i*(a//g)-j*c*u,j*g) == (x,y,z)
        return i,j,f
    return coord

@lru_cache(None)
def kernels(E):
    return [(h,b,v) for h in range(1,E+1) for v in range(1,E//h+1)
            for b in range(h) if gcd(h,b,v)==1]

def quotient_points(X, coord, kernel):
    h,b,v = kernel
    e = h*v
    # Images of the plane basis in C_e are v and beta, respectively.
    beta = next(-b+h*j for j in range(v+1) if gcd(v,-b+h*j)==1)
    assert gcd(v,beta,e)==1 and (b*v+v*beta)%e==0
    def image(r):
        i,j,f = coord(r)
        return (f,(i*v+j*beta)%e)
    return e,tuple(map(image,X)),image

def differences(D,e):
    return [[(x-u,(y-v)%e) for u,v in D] for x,y in D]

@lru_cache(None)
def anchor_bound(flat):
    # If the anchor lies in D and x belongs to it, write its placements
    # as x-d_j, j in J. In the block indexed by j, a hole already counted
    # in block l is recognized by the placement d_j-d_l in D coordinates.
    ids = [flat[10*i:10*i+10] for i in range(10)]
    singles = [sum(1<<d for d in row) for row in ids]
    P = [0]*1024
    for H in range(1,1024):
        b = H & -H
        m = singles[b.bit_length()-1]
        P[H] = m if b==H else P[H-b]&m
    freq = Counter(P[1:])
    assert 0 not in freq
    Jsets = set()
    for m in freq:
        if m.bit_count()<2:
            continue
        i = next(i for i,s in enumerate(singles) if m&s==m)
        Jsets.add(tuple(j for j,q in enumerate(ids[i]) if m>>q & 1))
    bysize = {k:[(m,w) for m,w in freq.items() if m.bit_count()>=k]
              for k in {len(J) for J in Jsets}}
    peak = 0
    for J in Jsets:
        eligible = bysize[len(J)]
        U = 1
        for pos,j in enumerate(J):
            earlier = sum(1<<ids[j][l] for l in J[:pos])
            U += sum(w for m,w in eligible if not m&earlier)
        peak = max(peak,U)
    return peak

def anchored_core(D,e,delta):
    # Anchor the singleton at zero. Count every nonempty hole in the ten
    # blocks D-d_j once, then discard a mask if its closed compatible
    # neighborhood cannot supply 1024 nonempty holes.
    Q = sorted({q for row in delta for q in row})
    ix = {q:i for i,q in enumerate(Q)}
    wid = {}
    single = []
    for f,t in Q:
        labels = [(f-x,(t-y)%e) for x,y in D]
        single.append(sum(1<<wid.setdefault(w,len(wid)) for w in labels))
    holes = {}
    for j in range(10):
        block = [ix[row[j]] for row in delta]
        H,P = [0]*1024,[0]*1024
        for z in range(1,1024):
            bit = z & -z
            i = block[bit.bit_length()-1]
            H[z] = H[z-bit] | (1<<i)
            P[z] = single[i] if z==bit else P[z-bit]&single[i]
            assert P[z] and holes.setdefault(H[z],P[z])==P[z]
    w = Counter(m for m in holes.values() if m.bit_count()>=2)
    while w and sum(w.values())>=1024:
        nex = {m:a for m,a in w.items()
               if sum(b for p,b in w.items() if m&p)>=1024}
        if len(nex)==len(w):
            break
        w = nex
    return sum(w.values())

prior = {(8,1,1):663,(7,2,1):399,(6,3,1):262,(6,2,2):248,
         (5,4,1):133,(5,3,2):102,(4,4,2):54,(4,3,3):40}

def sweep(L):
    X = [(j,int(i==1),int(i==2)) for i,l in enumerate(L) for j in range(l)]
    W = {sub(sub(x,y),z) for x in X for y in X for z in X}
    R = sorted({sign(sub(x,y)) for x,y in combinations(W,2)})
    rid = {r:i for i,r in enumerate(R)}
    flags = [1<<i for i in range(len(R))]
    forbidden = {sign(sub(x,y)) for x,y in combinations(X,2)}
    for i,l in enumerate(L):
        forbidden.update(sign(sub((l,int(i==1),int(i==2)),y)) for y in X)
    bad = sum(flags[rid[r]] for r in forbidden)

    tv = []
    for n in range(10,33):
        for s in range(1,n):
            if n%s or n//s<max(L):
                continue
            for a in range(n):
                for b in range(n):
                    if gcd(n,s,a,b)==1 and len({(j*s+i*a+h*b)%n for j,i,h in X})==10:
                        tv.append((n,s,a,b))
    tv = np.array(tv,dtype=np.int32)
    opts = []
    for r in R:
        match = (tv[:,1:] @ np.array(r,dtype=np.int32)) % tv[:,0] == 0
        opts.append(int.from_bytes(np.packbits(match,bitorder="little").tobytes(),"little"))
    entire = (1<<len(tv))-1

    line = {}
    for i,r in enumerate(R):
        g = gcd(*r)
        u = tuple(x//g for x in r)
        line[u] = line.get(u,0)|flags[i]
    same_line = [line[tuple(x//gcd(*r) for x in r)] for r in R]
    planes,E = {},{}
    for i,j in combinations(range(len(R)),2):
        c = cross(R[i],R[j])
        g = gcd(*c)
        if g:
            p = sign(tuple(x//g for x in c))
            planes[p] = planes.get(p,0)|flags[i]|flags[j]
            E[p] = max(E.get(p,0),g)

    counts, torsion, left = Counter(), Counter(), []
    peak = 0
    for p,mask in planes.items():
        coord = frame(p)
        ii = list(bits(mask))
        uv = [coord(R[i])[:2] for i in ii]
        seen = set()
        for h,b,v in kernels(E[p]):
            eq = sum(flags[i] for i,(x,y) in zip(ii,uv)
                     if y%v==0 and (x-b*(y//v))%h==0)
            if not eq or eq&bad or eq in seen:
                continue
            first = (eq&-eq).bit_length()-1
            if not eq&~same_line[first]:
                continue
            seen.add(eq)
            cand = entire
            for i in bits(eq):
                cand &= opts[i]
                if not cand:
                    break
            if cand:
                counts["small target exists"] += 1
                continue
            counts["no small target"] += 1
            e,D,image = quotient_points(X,coord,(h,b,v))
            assert len(set(D))==10
            assert sum(flags[i] for i,r in enumerate(R) if image(r)==(0,0))==eq
            torsion[e] += 1
            delta = differences(D,e)
            ids = {}
            sig = tuple(ids.setdefault(q,len(ids)) for row in delta for q in row)
            U = anchor_bound(sig)
            peak = max(peak,U)
            if U <= 1024:
                counts["local exclusion"] += 1
            else:
                rem = anchored_core(D,e,delta)
                if rem < 1024:
                    counts["core exclusion"] += 1
                else:
                    left.append((p,(h,b,v),U,rem))
    # No target is a subset of the previous run's unverified strata.
    # Equality of counts proves we tested precisely its previously open set.
    assert counts["no small target"] <= prior[L]
    print(L,dict(counts),"previous misses with a small target",
          prior[L]-counts["no small target"],
          "image orders used",dict(sorted(torsion.items())),
          "maximum exact local U on no-small-target strata",peak,
          "unresolved after core",len(left),left[:8],flush=True)

for L in prior:
    sweep(L)
print("distinct exact difference geometries evaluated",anchor_bound.cache_info().currsize)
```
