```python
from collections import Counter
from pathlib import Path
import importlib.util
import numpy as np
import sympy as sp

print("Catalogue alternatives:",
      {s: importlib.util.find_spec(s) is not None for s in ("sage", "libgap", "gappy")},
      {s: Path(s).is_dir() for s in ("/usr/share/gap/pkg/primgrp",
                                      "/usr/local/share/gap/pkg/primgrp")}, flush=True)

# PSL(2,p) on cosets of explicitly generated A4, S4, and A5 subgroups.
def action(p, m):
    size = {3:12, 4:24, 5:60}[m]
    inv = [0] + [pow(a, -1, p) for a in range(1, p)]
    I = (1, 0, 0, 1)
    def norm(g):
        g = tuple(x % p for x in g)
        return tuple(-x % p for x in g) if (g[0] or g[1]) > p//2 else g
    def times(g, h):
        a,b,c,d = g
        e,f,s,t = h
        return norm((a*e+b*s, a*f+b*t, c*e+d*s, c*f+d*t))
    x = norm((0, -1, 1, 0))
    def find_H():
        for a in range(p):
            bc = (a*(1-a)-1) % p
            for b in range(p):
                for c in ([bc*inv[b] % p] if b else ([] if bc else range(p))):
                    y = norm((a,b,c,1-a))
                    xy = times(x,y)
                    z = I
                    for j in range(1, m+1):
                        z = times(z,xy)
                        if z == I:
                            break
                    if j != m or z != I:
                        continue
                    H, seen = [I], {I}
                    for h in H:
                        for s in (x,y):
                            v = times(h,s)
                            if v not in seen:
                                H.append(v)
                                seen.add(v)
                    assert len(H) == size
                    return y, np.array(H, dtype=np.int32)
        raise ValueError(("no triangle generators", p, m))
    y, H = find_H()

    def mul(g,h):
        a,b,c,d = np.moveaxis(g,-1,0)
        e,f,s,t = np.moveaxis(h,-1,0)
        out = np.stack((a*e+b*s, a*f+b*t, c*e+d*s, c*f+d*t), axis=-1) % p
        neg = np.where(out[...,0] != 0, out[...,0], out[...,1]) > p//2
        return np.where(neg[...,None], -out % p, out)
    def key(g):
        a,b,c,d = np.moveaxis(g,-1,0)
        row = np.where(a != 0, (a-1)*p+b, (p//2)*p+b-1)
        return row*p + np.where(a != 0,c,d)

    order = p*(p*p-1)//2
    ix = np.arange(order, dtype=np.int32)
    row, free = ix//p, ix%p
    nz = row < (p//2)*p
    a = np.where(nz,row//p+1,0)
    b = np.where(nz,row%p,row-(p//2)*p+1)
    iv = np.array(inv, dtype=np.int32)
    c = np.where(nz,free,-iv[b] % p)
    d = np.where(nz,(1+b*c)*iv[a] % p,free)
    E = np.stack((a,b,c,d),axis=-1)
    assert np.array_equal(key(E),ix) and tuple(E[0]) == I
    coset = np.full(order,-1,dtype=np.int32)
    reps = []
    for h in range(order):
        if coset[h] < 0:
            members = key(mul(E[h],H))
            assert np.all(coset[members] < 0)
            coset[members] = len(reps)
            reps.append(h)
    V = E[reps]
    n = len(V)
    assert n*size == order and coset.min() == 0
    perm = [coset[key(mul(np.array(s),V))] for s in (x,y)]
    color = np.full(n,-1,dtype=np.int32)
    seeds, sizes = [], []
    for h in range(n):
        if color[h] >= 0:
            continue
        j = len(seeds)
        seeds.append(h)
        orb = [h]
        color[h] = j
        for v in orb:
            for g in perm:
                w = g[v]
                if color[w] < 0:
                    color[w] = j
                    orb.append(w)
        sizes.append(len(orb))
    r = len(seeds)
    Q = np.empty((r,r,r),dtype=np.int16)
    for h,v in enumerate(seeds):
        image = coset[key(mul(V[v],V))]
        assert np.all(np.bincount(image,minlength=n) == 1) and image[0] == v
        Q[:,h,:] = np.bincount(color*r+color[image],minlength=r*r).reshape(r,r)
    return n, Q, np.array(sizes), [tuple(map(int,V[v])) for v in seeds], (x,y)

def bitrows(M):
    return [int.from_bytes(v.tobytes(),"little")
            for v in np.packbits(M != 0,axis=1,bitorder="little")]

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def layers(rows):
    front = seen = 1
    result = []
    while front:
        result.append(front)
        reach = 0
        for j in indices(front):
            reach |= rows[j]
        front = reach & ~seen
        seen |= front
    return result, seen == (1 << len(rows))-1

def array(M,L):
    L = [list(indices(mask)) for mask in L]
    B,C = [],[]
    for i,layer in enumerate(L):
        for j,acc in ((i-1,C),(i+1,B)):
            if 0 <= j < len(L):
                counts = M[np.ix_(layer,L[j])].sum(axis=1)
                if np.any(counts != counts[0]):
                    return None
                acc.append(int(counts[0]))
    return tuple(B),tuple(C)

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    b,c = (*b,0),(0,*c)
    a = [k-b[i]-c[i] for i in range(d+1)]
    x = sp.symbols("x")
    poly = lambda z: sp.Poly(z,x,domain=sp.QQ)
    X,one = poly(x),poly(1)
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*c[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso) == d+1 and iso[-1][0] == (k,k)
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
    def sign(q):
        if lo == hi:
            return int(sp.sign(q.eval(lo)))
        if q.is_zero or P.gcd(q).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while q.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(q.eval((l+h)/2)))
    tests = []
    for i in range(d//2+1,d-1):
        polys = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        signs = tuple(map(sign,polys))
        tests.append((i,signs))
        if signs == (1,1):
            print("STRICT WIN",arr,"P",P.as_expr(),"interval",(lo,hi),
                  "cross products",[q.as_expr() for q in polys],flush=True)
    return (lo,hi),tests

def screen(p,m):
    n,Q,sizes,reps,gens = action(p,m)
    r = len(Q)
    assert np.all((Q[:,:,0] != 0).sum(axis=1) == 1)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.array_equal(rev[rev],np.arange(r))
    live, singles, realized = [],Counter(),[]
    for j in range(1,r):
        t = int(rev[j])
        if t < j:
            continue
        M = Q[j] if j == t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        rows = bitrows(M)
        L,connected = layers(rows)
        if not connected:
            print("IMPRIMITIVE",p,m,n,r,"disconnected orbital",j,flush=True)
            return
        d = len(L)-1
        singles[d] += 1
        if d >= 5:
            name = tuple(reps[z] for z in sorted({j,t}))
            live.append((name,rows,M))
            arr = array(M,L)
            if arr:
                realized.append(((name,),arr))
    multi = Counter()
    def extend(start,rows,mat,names):
        for z in range(start,len(live)):
            name,extra,add = live[z]
            both = [a|b for a,b in zip(rows,extra)]
            L,connected = layers(both)
            assert connected
            d = len(L)-1
            multi[d] += 1
            if d >= 5:
                M = mat+add
                arr = array(M,L)
                if arr:
                    realized.append((names+(name,),arr))
                extend(z+1,both,M,names+(name,))
    for z,(name,rows,M) in enumerate(live):
        extend(z+1,rows,M,(name,))
    print("PRIMITIVE p,m,n,rank",p,m,n,r,"single d",dict(sorted(singles.items())),
          "multi d visited",dict(sorted(multi.items())),"DR",len(realized),flush=True)
    for names,arr in realized:
        print("  generators",gens,"coset orbital reps",names,"array",arr,
              "theta1 interval, interior signs vs endpoints",certificate(arr),flush=True)

for p in map(int,sp.primerange(17,80)):
    for m,h,eligible in [(3,12,p%8 in (3,5) and p%5 in (2,3)),
                         (4,24,p%8 in (1,7)), (5,60,p%5 in (1,4))]:
        if eligible and 257 <= p*(p*p-1)//(2*h) <= 4095:
            screen(p,m)
```
