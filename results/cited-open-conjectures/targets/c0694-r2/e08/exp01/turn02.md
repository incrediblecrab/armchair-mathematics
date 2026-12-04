```python
from pathlib import Path
src = r'''
from itertools import permutations, combinations
from collections import Counter
from math import factorial, prod
from functools import lru_cache

N = 16
I = bytes(range(N))
W = [(0,) + w for w in permutations((1,2,3))]
T = list(combinations(range(N),2))

def cyc(*ww):
    g = bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]):
            g[i] = j
    return bytes(g)

def canon(g,m):
    h = bytearray(I)
    used = (1<<m)-1
    k = m
    for i in range(m):
        j = i
        v = g[i]
        while v >= m:
            used |= 1<<v
            h[j] = k
            j = k
            k += 1
            v = g[v]
        h[j] = v
    lens = []
    for i in range(m,N):
        if used>>i & 1 or g[i]==i:
            continue
        v = i
        d = 0
        while not (used>>v & 1):
            used |= 1<<v
            v = g[v]
            d += 1
        lens.append(d)
    for d in sorted(lens):
        for j in range(k,k+d-1):
            h[j] = j+1
        h[k+d-1] = k
        k += d
    return bytes(h)

@lru_cache(None)
def osize(g,m):
    used = 0
    lens = Counter()
    for i in range(N):
        if used>>i & 1:
            continue
        v = i
        d = 0
        marked = False
        while not (used>>v & 1):
            used |= 1<<v
            d += 1
            marked |= v<m
            v = g[v]
        if not marked:
            lens[d] += 1
    return factorial(N-m)//prod(d**a*factorial(a) for d,a in lens.items())

def parts(k,lo=2):
    if k==0:
        yield ()
    for h in range(lo,k+1):
        for u in parts(k-h,h):
            yield (h,)+u

def gaps(k,m):
    if m==1:
        yield (k,)
    else:
        for j in range(k+1):
            for u in gaps(k-j,m-1):
                yield (j,)+u

def odd4(s):
    for k in range(s+1):
        for r in range(k+1):
            for ds in gaps(r,4):
                for ls in parts(k-r):
                    for sig in permutations(range(4)):
                        sign = sum(sig[i]>sig[j] for i,j in combinations(range(4),2))
                        if (sign+k-len(ls))%2==0:
                            continue
                        g = bytearray(I)
                        v = 4
                        for i,d in enumerate(ds):
                            j = i
                            for a in range(d):
                                g[j] = v
                                j = v
                                v += 1
                            g[j] = sig[i]
                        for d in ls:
                            for j in range(v,v+d-1):
                                g[j] = j+1
                            g[v+d-1] = v
                            v += d
                        yield bytes(g)

@lru_cache(None)
def fiber(g):
    out = Counter()
    for p in range(4,N):
        h = bytearray(g)
        h[4],h[p] = h[p],h[4]
        h = bytes(p if v==4 else 4 if v==p else v for v in h)
        out[canon(h,5)] += 1
    # Slot 0 marks a fixed outside point. Other slots mark moved points.
    order = sorted(out,key=lambda a:(a[4]!=4,a))
    assert order[0][4]==4
    for b in order:
        assert canon(b,4)==g and osize(b,5)*12==out[b]*osize(g,4)
    return tuple((b,out[b]) for b in order)

pins = {}
for i,w in enumerate(W):
    for k in range(5):
        h = cyc(w,(4,5)) if k==4 else cyc(w[:k+1]+(4,)+w[k+1:])
        pins[canon(h,4)] = 5*i+k
assert len(pins)==30

def tag(g):
    # -3: id=1; -2: forbidden by id; -1: free; >=0: one of 30 candidate orbits
    if g==I: return -3
    if sum(i!=v for i,v in enumerate(g)) in (3,4): return -2
    return pins.get(g,-1)

def neighbors(g,m):
    h = bytearray(g)
    out = Counter()
    for i,j in T:
        h[i],h[j] = h[j],h[i]
        out[canon(h,m)] += 1
        h[i],h[j] = h[j],h[i]
    size = osize(g,m)
    row = {}
    for b,v in out.items():
        a,rem = divmod(v*size,osize(b,m))
        assert not rem and a>0
        row[b] = a
    return row

def build(s):
    Q = list(odd4(s))
    R = [neighbors(q,4) for q in Q]
    O = sorted(set().union(*(r.keys() for r in R)))
    F = {o:fiber(o) for o in O}
    q5 = [b for q in Q for b,h in fiber(q)]
    r5 = [neighbors(b,5) for b in q5]
    owners = {b:(o,j) for o in O for j,(b,h) in enumerate(F[o])}
    assert all(b in owners for row in r5 for b in row)
    # x[p,off] = X[o] - sum_j z[p,o,j]. Store coefficients on X and z.
    H,D = [],[]
    for row in r5:
        h,d = {},{}
        for b,a in row.items():
            o,j = owners[b]
            if j:
                d[b] = d.get(b,0)+a
            else:
                h[o] = a
                for c,mul in F[o][1:]:
                    d[c] = d.get(c,0)-a
        H.append(h)
        D.append({b:v for b,v in d.items() if v})
    return Q,R,O,F,q5,H,D,owners

def contrast2(q5,D,owners,cap):
    # Subtract two marker equations. X and RHS disappear, and every pinned
    # candidate orbit has a single moved-marker role (membership bit).
    free = sorted({b for d in D for b in d if tag(owners[b][0])==-1})
    idx = {b:i for i,b in enumerate(free)}
    piv = {}
    obs = {}
    used = 0
    for q,d in zip(q5,D):
        if osize(q,5)>cap: continue
        used += 1
        x=y=0
        for b,a in d.items():
            if not (a&1): continue
            t = tag(owners[b][0])
            if t==-1: x ^= 1<<idx[b]
            if t>=0: y ^= 1<<t
        while x:
            k = x.bit_length()-1
            if k not in piv:
                piv[k] = (x,y)
                break
            u,v = piv[k]
            x ^= u
            y ^= v
        if not x:
            while y:
                k = y.bit_length()-1
                if k not in obs:
                    obs[k] = y
                    break
                y ^= obs[k]
    return used,len(piv),[hex(v) for k,v in sorted(obs.items())]
'''
Path("m16six_proj.py").write_text(src)
from m16six_proj import *
Q,R,O,F,q5,H,D,owners = build(3)
print("four odd/even; five odd/even:",len(Q),len(O),len(q5),len(owners))
print("pinned orbit tag counts:",Counter("free" if tag(o)==-1 else "zero" if tag(o)==-2 else "id" if o==I else "choice" for o in O))
for cap in (1,11,55,110,330,990,2000,10**20):
    print("GF(2) contrast: cap, rows, free rank, necessary syndrome masks:",cap,*contrast2(q5,D,owners,cap))
```
