```python
from math import comb
from operator import mul
from functools import cache
from collections import Counter
from fractions import Fraction

# Stress the same family beyond the exhaustive 20-path cutoff.
# Include nearly bidirected, one remaining bidirected, balanced, and
# oppositely oriented long/short paths. Tuples are (forward, return, bidirected).
def orientations(n):
    S = set()
    for b in sorted({0, 1, n//3, n//2, n-2, n-1, n}):
        if 0 <= b <= n:
            q = n-b
            for f in {0, 1, q//2, (q+1)//2, q-1, q}:
                if 0 <= f <= q:
                    S.add((f, q-f, b))
    return sorted(S)

def swap(a):
    return a[1], a[0], a[2]

def tri(s):
    return (s+1)*(s+2)//2 if s >= 0 else 0

def rows(ell, k, types, radius):
    heights = range(-radius, radius+1)
    if ell == 2:
        F = [max(0, 2*k-z+1) for z in heights]
        B = [max(0, 2*k-abs(z)+1) for z in heights]
    else:
        F = [tri(3*k-z) for z in heights]
        B = [tri(3*k-abs(z))-3*tri(k-abs(z)-1) for z in heights]
    powers = {i: [v**i for v in F] for i in {e for a in types for e in a[:2]}}
    bpowers = {i: [v**i for v in B] for i in {a[2] for a in types}}
    return {a: [x*y*z for x,y,z in zip(powers[a[0]], reversed(powers[a[1]]), bpowers[a[2]])]
            for a in types}

@cache
def mats(d, K):
    c = [(-1)**j*comb(d+1,j) for j in range(K+1)]
    H = [c[:k+1][::-1] for k in range(K+1)]
    G = [[comb(d-2*j,i-j) for j in range(i)] for i in range(d//2+1)]
    return H,G

def transform(L, d):
    H,G = mats(d,len(L)-1)
    h = [sum(map(mul,row,L)) for row in H]
    g = []
    for i,row in enumerate(G):
        g.append(h[i]-sum(map(mul,row,g)))
    assert h[0] == g[0] == 1
    assert all(h[k] == h[d-k] for k in range(d//2+1,len(h)))
    return h,g

def values(n2, n3, pairs, K):
    aa, bb = {a for a,b in pairs}, {b for a,b in pairs}
    L = {ab: [] for ab in pairs}
    for k in range(K+1):
        radius = (2 if all(a[2] for a in aa) else 3)*k
        A, B = rows(2,k,aa,radius), rows(3,k,bb,radius)
        for ab,seq in L.items():
            a,b = ab
            seq.append(sum(map(mul,A[a],B[b])))
    return L

total = Counter()
for p in (32,64,128,256):
    by_p = Counter()
    closest = None
    splits = (0,p//2,p) if p == 256 else (0,1,p//4,p//2,3*p//4,p-1,p)
    for n2 in splits:
        n3 = p-n2
        d = 1+n2+2*n3
        pairs = [(a,b) for a in orientations(n2) for b in orientations(n3)
                 if a[2]+b[2] and (a,b) >= (swap(a),swap(b))]
        control = ((0,0,n2),(0,0,n3))
        data = values(n2,n3,pairs,d//2+1)
        _,g0 = transform(data[control],d)
        for ab,L in data.items():
            h,g = transform(L,d)
            if min(g) < 0:
                full = values(n2,n3,[ab],d)[ab]
                hh,gg = transform(full,d)
                assert gg == g
                print("NEGATIVE: length-2 and length-3 triples, d, L(0..d), h*, gamma")
                print(ab,d,full,hh,gg,flush=True)
                raise SystemExit
            by_p["tested"] += 1
            by_p["zero in nonconstant gamma"] += 0 in g[1:]
            if ab == control:
                by_p["controls"] += 1
                continue
            delta = [x-y for x,y in zip(g[1:],g0[1:])]
            rel = "falls below control" if min(delta)<0 else (
                "ties a nonconstant coefficient" if min(delta)==0 else "strictly above throughout")
            by_p[rel] += 1
            for i,u in enumerate(delta,1):
                v = g0[i]
                if v and (closest is None or u*closest[1] < closest[0]*v):
                    closest = (u,v,ab,i)
    total.update(by_p)
    u,v,ab,i = closest
    print("p =",p,dict(by_p),flush=True)
    print("least fractional excess over matched control:",Fraction(u,v),
          "at",ab,"index",i,flush=True)
print("total:",dict(total))
```
