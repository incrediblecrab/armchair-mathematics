```python
from functools import lru_cache
from fractions import Fraction as Q
from math import comb
from random import Random
from time import monotonic
from collections import Counter
import sympy as sp

# A tuple p represents sum_j p[j] binom(u,j), hence T[p] = sum_j p[j](x-1)^j.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)

@lru_cache(32768)
def plus_shift(p):                 # S(u+1)
    return tuple(a+b for a,b in zip(p+(0,), (0,)+p)) if p else ()

@lru_cache(65536)
def values(p, D):
    b = list(p)
    out = []
    for _ in range(D+1):
        out.append(b[0])
        for j in range(len(b)-1):
            b[j] += b[j+1]
    return tuple(out)

@lru_cache(65536)
def neg_product(p, q):
    if not p or not q:
        return ()
    D = len(p)+len(q)-2
    v = [-a*b for a,b in zip(values(p,D), values(q,D))]
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return tuple(out)

def total(polys):
    s = []
    for p in polys:
        if len(p)>len(s):
            s.extend([0]*(len(p)-len(s)))
        for j,v in enumerate(p):
            s[j] += v
    return trim(s)

def connected(L,a):
    if len(a)>len(L):
        return False
    A = a+(0,)*(len(L)-len(a))
    ended = False
    for i,(l,v) in enumerate(zip(L,A)):
        if l<v or (l>v and (ended or (i and l<A[i-1]))):
            return False
        ended |= l==v
    return L[0]>A[0]

def cuts(w,a,d):
    # Both (w-1,c)/a and (w-1,d)/c must be connected and retain the tip.
    n = max(len(a),len(d)+1)
    A = a+(0,)*(n+2-len(a))
    B = d+(0,)*(n+2-len(d))
    def gen(i,p,prev,left_end,right_end):
        if i==n:
            yield p
            return
        lo = A[i+1]
        hi = min(max(0,prev-1), B[i-1] if i else w-2)
        if left_end:
            hi = min(hi,A[i+1])
        if i and (right_end or prev>B[i-1]):
            lo = max(lo,B[i-1])
        for v in range(lo,hi+1):
            if A[i+1]<v<A[i]:
                continue
            yield from gen(i+1, p+(v,) if v else p, v,
                           left_end or v==A[i+1],
                           right_end or (i>0 and v==B[i-1]))
    yield from gen(0,(),w-1,False,False)

def split_terms(w,a,d):
    for c in cuts(w,a,d):
        p,q = G(w-1,a,c), G(w-1,c,d)
        if p and q:
            yield c, neg_product(plus_shift(p),(0,)+q)

@lru_cache(150000)
def G(w,a,b):                      # G_{w-1}[a,b], outer partition (w,)+b
    if w==1:
        assert not a and not b
        return (1,)
    A = bool(a and a[0]==w-1)
    B = bool(b and b[0]==w-1)
    if A and not B:
        return (1,) if a[1:]==b else ()
    if A:
        h = G(w-1,a[1:],b[1:])
        return (0,)+tuple(-v for v in h) if h else ()
    if not B:
        return plus_shift(G(w-1,a,b))
    return total(p for _,p in split_terms(w,a,b[1:]))

x = sp.symbols("x")
def factor(p):
    return sp.factor(sum(v*(x-1)**j for j,v in enumerate(p)))

def exact(p,r):
    return sum(v*(r-1)**j for j,v in enumerate(p))

base = list(split_terms(3,(1,),(1,)))
print("base: c, transformed term, value at 3/4")
for c,p in base:
    print(c, factor(p), exact(p,Q(3,4)))
assert dict((c,exact(p,Q(3,4))) for c,p in base)[(1,)] == Q(-9,128)
print("base full:",factor(total(p for _,p in base)),flush=True)

# Check the pruning against literal enumeration of intermediate strict partitions.
def parts(m):
    return [tuple(i+1 for i in reversed(range(m)) if mask>>i&1)
            for mask in range(1<<m)]
for w in range(2,7):
    U = parts(w-2)
    for a in U:
        for d in U:
            brute = {c for c in U if connected((w-1,)+c,a)
                     and connected((w-1,)+d,c)}
            assert brute == set(cuts(w,a,d)), (w,a,d)
assert factor(G(4,(2,),(3,1))) == sp.factor(2*x**2*(1-x)**2)
assert sp.expand(factor(G(5,(2,),(4,2,1))) -
                 2*x**3*(1-x)**3*(1+x+2*x*(1-x)))==0
print("small split checks passed",flush=True)

points = ((3,4),(7,8),(1,4),(1,8))
@lru_cache(1024)
def weights(D,p,q):
    return tuple((p-q)**j*q**(D-j) for j in range(D+1))

def bern(h):
    d=len(h)-1
    return tuple(sum((-1)**j*h[j]*comb(d-j,i) for j in range(d-i+1))
                 for i in range(d+1))

def evaluate(L,a):
    ts = list(split_terms(L[0],a,L[2:]))
    assert ts
    H = total(h for _,h in ts)
    D = max(len(h) for _,h in ts)-1
    records = []
    for p,q in points:
        W = weights(D,p,q)
        nums = [sum(v*b for v,b in zip(h,W)) for _,h in ts]
        s, norm = sum(nums),sum(map(abs,nums))
        assert norm or not s
        records.append((Q(s,norm) if norm else None, Q(s,q**D),
                        Q(norm,q**D), sum(n<0 for n in nums),len(nums)))
    return records,H

rng = Random(710193)
def seed(w):
    L = [w,w-1]
    while L[-1]>2:
        t = L[-1]-rng.choice((1,1,2,2,3,4))
        if t<1:
            break
        L.append(t)
    a = []
    for v in L[1:]:
        t = min(a[-1]-1 if a else w-2, v-rng.choice((0,0,1,1,2,3)))
        if t<1:
            break
        a.append(t)
    return tuple(L),tuple(a)

def mutate(L,a):
    outer = rng.randrange(2)
    vals = set(L[2:] if outer else a)
    w = L[0]
    for _ in range(rng.choice((1,1,1,2,3))):
        mode = rng.randrange(4)
        if mode<3 and vals:
            v = rng.choice(sorted(vals))
            vals.remove(v)
            if mode<2:
                t = v+rng.choice((-2,-1,1,2))
                if 1<=t<=w-2:
                    vals.add(t)
        else:
            vals.add(rng.randint(1,w-2))
    t = tuple(sorted(vals,reverse=True))
    return (L[:2]+t,a) if outer else (L,t)

def admissible(L,a):
    return (bool(a) and len(L)-len(a)>=2 and 12<=sum(L)-sum(a)<=52
            and connected(L,a))

start=monotonic()
widths=(15,16,17,18,19,20,21,22,23,24)
seen=set()
beam=[[] for _ in points]
best=[None]*len(points)
counts=Counter()
bc=Counter()
neg=None
for step in range(60000):
    if len(seen)>=1400 or monotonic()-start>155:
        break
    if step%5<2 or not beam[step%4]:
        L,a = seed(rng.choice(widths))
    else:
        pool=beam[step%4]
        _,parent,inner = rng.choice(pool)
        L,a = mutate(parent,inner)
    if (L,a) in seen or not admissible(L,a):
        continue
    rec,H=evaluate(L,a)
    seen.add((L,a))
    counts[L[0]]+=1
    B=bern(H)
    bc["nonnegative" if B and min(B)>=0 else "other"]+=1
    for j,(r,h,norm,k,n) in enumerate(rec):
        if r is None:
            continue
        item=(r,L,a)
        beam[j].append(item)
        beam[j].sort()
        del beam[j][16:]
        if best[j] is None or item<best[j][0]:
            best[j]=(item,h,norm,k,n,B)
        if h<0:
            neg=(L,a,points[j],h,H)
            break
    if neg:
        break
print("searched", len(seen), "exact widths", sorted(counts.items()),
      "minimal-degree Bernstein vectors",dict(bc))
for pt,v in zip(points,best):
    if v:
        (r,L,a),h,norm,k,n,B=v
        print("point",pt,"best ratio",r,"L",L,"mu",a,"H",h,"abs_sum",norm,
              "negative terms",k,"of",n,"Bernstein nonzeros",
              [(i,b) for i,b in enumerate(B) if b])
print("negative full density:",neg,flush=True)
```
