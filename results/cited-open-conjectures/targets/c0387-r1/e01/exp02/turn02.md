```python
from math import comb
from functools import lru_cache
from collections import Counter
from operator import mul

@lru_cache(None)
def sides(r, R, cap):
    # Positive lengths congruent to r, sorted, with at most one direct arc.
    rows = [[] for _ in range(cap + 1)]
    def emit(side, cost, lo):
        if side:
            rows[cost].append(side)
        for a in range(lo, cap - cost + 2, R):
            emit(side + (a,), cost + a - 1, a if a > 1 else a + R)
    emit((), 0, r)
    return rows

@lru_cache(None)
def types(f):
    return tuple((a,n) for a,n in Counter(f).items() if a > 1)

@lru_cache(12000)
def factor(a, n, delta, W, k):
    b = k*delta + a-1
    return tuple(comb(b+u, a-1)**n for u in range(k*W+1))

@lru_cache(16000)
def values(f, R, W, k):
    v = None
    for a,n in types(f):
        p = factor(a,n,(a-f[0])//R,W,k)
        v = p if v is None else tuple(map(mul,v,p))
    return v if v is not None else (1,)*(k*W+1)

def Lvals(f,b,R,K):
    W = (f[0]+b[0])//R
    return [sum(map(mul,values(f,R,W,k),reversed(values(b,R,W,k))))
            for k in range(K+1)]

@lru_cache(None)
def transform(d,s):
    rows = []
    for i in range(s//2+1):
        row = [(-1)**(i-j)*comb(d+1,i-j) for j in range(i+1)]
        for j,old in enumerate(rows):
            c = comb(s-2*j,i-j)
            for u,x in enumerate(old):
                row[u] -= c*x
        rows.append(row)
    return rows

def check_full(f,b,R):
    d = 1+sum(a-1 for a in f+b)
    s = d+1-R
    M = -f[0]
    arcs = [(a,e,(a+e*M)//R) for e,F in [(1,f),(-1,b)] for a in F]
    L = []
    for k in range(d+1):
        v = 0
        for z in range(-k*((b[0]-M)//R), 1):
            p = 1
            for a,e,C in arcs:
                p *= comb(k*C-e*z+a-1,a-1)
            v += p
        L.append(v)
    h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)) for i in range(d+1)]
    assert h == h[:s+1][::-1]+[0]*(d-s)
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
    return dict(R=R,M=M,forward=f,back=b,d=d,s=s,L=L,h=h[:s+1],gamma=g)

total = Counter()
unexpected = []
near = None
for R in range(2,33):
    D = 32 if R==2 else 40 if R<=4 else 48 if R<=8 else 65
    stat = Counter()
    for r in range(1,R+1):
        t = (-r)%R or R
        if r>t:
            continue
        F = sides(r,R,D-1)
        B = sides(t,R,D-1)
        for n,ff in enumerate(F):
            if not ff:
                continue
            for m in range(n if r==t else 0,D-n):
                d = 1+n+m
                s = d+1-R
                for f in ff:
                    for b in B[m]:
                        if r==t and n==m and f>b:
                            continue
                        W = (f[0]+b[0])//R
                        mixed = (f[0]!=f[-1] or b[0]!=b[-1])
                        L = Lvals(f,b,R,s//2)
                        g = [sum(map(mul,row,L)) for row in transform(d,s)]
                        if min(g)<0:
                            print("NEGATIVE",next(i for i,x in enumerate(g) if x<0),
                                  check_full(f,b,R),flush=True)
                            raise SystemExit
                        stat["tested"] += 1
                        stat["mixed"] += mixed
                        stat["d>20"] += d>20
                        stat["coefficients_i>0"] += len(g)-1
                        stat["zero_vectors"] += 0 in g
                        # At uniform lengths and W=1, the height sum is a
                        # convolution. Odd degrees on both sides force a top zero.
                        forced = (not mixed and W==1 and
                                  (len(f)-1)*(f[0]-1)%2==1 and
                                  (len(b)-1)*(b[0]-1)%2==1)
                        if [i for i,x in enumerate(g) if x==0] != ([s//2] if forced else []):
                            stat["other_zero_patterns"] += 1
                            if len(unexpected)<4:
                                unexpected.append((R,f,b,g))
                        if d>20 and mixed and s>=6 and (near is None or g[-1]<near[0]):
                            near = (g[-1],R,f,b,d,s,tuple(g))
    total.update(stat)
    print("R",R,"max_d",D,"tested",stat["tested"],"mixed",stat["mixed"],
          "zero_vectors",stat["zero_vectors"],"other_patterns",stat["other_zero_patterns"],
          flush=True)
    sides.cache_clear()
    values.cache_clear()
    factor.cache_clear()
    types.cache_clear()

print("totals",dict(total),"unexpected zero patterns",unexpected)
print("least final gamma among mixed d>20,s>=6",near)
```
