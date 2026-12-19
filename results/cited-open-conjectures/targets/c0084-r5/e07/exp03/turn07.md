```python
from collections import Counter
from itertools import combinations
import numpy as np

def e8_certificate():
    I = np.eye(8, dtype=np.int32)
    A = 2*I.copy()
    for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
        A[i-1,j-1] = A[j-1,i-1] = -1
    def key(v): return tuple(map(int,v))
    roots = list(map(key,I)); seen = set(roots)
    for r in roots:
        for k,d in enumerate(A@r):
            if d<0:
                z = key(np.array(r)-d*I[k])
                if z not in seen: roots.append(z); seen.add(z)
    assert len(roots)==120
    R = np.array(roots)
    def reflect(p,r): return p-(p@r)*(A@r)
    def peel(p):
        p = p.copy(); ks = []
        while np.any(p<0):
            k = int(np.flatnonzero(p<0)[0]); ks.append(k); p -= p[k]*A[k]
        return p,ks
    def apply(ks,p):
        for k in reversed(ks): p = p-p[k]*A[k]
        return p
    def inside(ks): return 0 in ks and 7 in ks
    def desc(ks):
        images = I.copy()
        for k in reversed(ks): images[:,k] -= images@A[k]
        return tuple(1+k for k in range(8) if np.all(images[k]<=0))
    def escapes(p):
        return [key(r) for r in R if not inside(peel(reflect(p,r))[1])]

    gamma = np.array((2,3,4,6,5,4,3,1))
    delta = np.array((0,1,1,2,2,2,2,1))
    alpha = (1,0,1,1,1,1,1,0)
    f,g = reflect(I[0],gamma),reflect(I[7],delta)
    dom,ks = peel(f+g)
    assert np.array_equal(dom,I[0]+I[7])
    assert np.array_equal(apply(ks,I[0]),f) and np.array_equal(apply(ks,I[7]),g)
    p = apply(ks,np.ones(8,dtype=np.int32))
    bad = escapes(p)
    assert len(ks)==44 and desc(ks)==(1,) and set(bad)=={key(gamma),key(delta)}
    hist = Counter(); eligible = []
    for r in R:
        p1 = reflect(p,r); _,ks1 = peel(p1)
        if len(ks1)>=len(ks) or not inside(ks1): continue
        bad1 = escapes(p1); d = 120-len(bad1); hist[d] += 1
        if not set(desc(ks1)).intersection(range(2,8)):
            eligible.append((key(r),120-len(ks1),d,bad1))
    assert hist=={118:10,119:32}
    assert {(r,l,d) for r,l,d,_ in eligible}=={(key(I[6]),77,118),(alpha,77,119)}
    assert next(ex for r,l,d,ex in eligible if r==alpha)==[key(delta)]
    print("E8 x: length",120-len(ks),"degree",120-len(bad),"escapes",bad)
    print("all actual upward products in interval by degree",dict(hist),
          "complete eligible list (root,length,degree,escapes)",eligible)

def d_certificate(n):
    T = [(a,b,s) for a,b in combinations(range(1,n+1),2) for s in (1,-1)]
    m = len(T)
    u = (1,3,-4,-2,*range(5,n+1))
    def left(p,t):
        a,b,s = t
        return tuple((1 if h>0 else -1)*(s*b if abs(h)==a else
                     s*a if abs(h)==b else abs(h)) for h in p)
    def inside(p):
        return set(p[:2])!={1,2} and set(p[:4])!={1,2,3,4}
    def escapes(p):
        return [t for t in T if not inside(left(p[:4],t))]
    def length(p):
        return sum(2*int(a<0) if abs(a)<abs(b) else 1 for a,b in combinations(p,2))
    def negative(a,b):
        return (a if abs(a)<abs(b) else b)<0
    def minimal(p):
        return (not any(negative(p[k-1],-p[k]) for k in range(1,n) if k not in (2,4))
                and not negative(p[-2],p[-1]))
    bad = escapes(u); l = length(u); hist = Counter(); eligible = []
    assert inside(u) and minimal(u) and set(bad)=={(2,3,1),(2,4,-1)}
    for t in T:
        p = left(u,t); l1 = length(p)
        if l1>=l or not inside(p): continue
        ex = escapes(p); d = m-len(ex); hist[d] += 1
        if minimal(p): eligible.append((t,l-l1,d,ex))
    assert l==4*n-14 and hist=={m-1:4*(n-4)}
    assert eligible==[((4,5,1),1,m-1,[(2,3,1)])]
    print("D",n,"length x",m-l,"degree x = length w",m-len(bad),
          "all actual upward products by degree",dict(hist),
          "complete eligible list (label,gap,degree,escapes)",eligible)

e8_certificate()
for n in (8,10,32): d_certificate(n)
```
