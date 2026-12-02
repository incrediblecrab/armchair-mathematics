```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, prod
from operator import mul
from time import monotonic
try:
    from math import sumprod
except ImportError:
    def sumprod(x, y):
        return sum(map(mul, x, y))

# Extend the exhaustive R=1 frontier. Together with the R>=2 runs this
# gives a degree bound, not just a dimension bound: with shortest lengths
# a,b and extra-path internal-vertex cost E, s=(W-1)R+E, W=(a+b)/R.
D = 28

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n+1):
        for rest in partitions(n-j, j):
            yield (j+1,) + rest

sides = []
for n in range(D):
    row = defaultdict(list)
    for p in partitions(n):
        if p:
            row[p[0]].append(p)
        row[1].append((1,)+p)
    sides.append(row)

@cache
def terms(side):
    return tuple((a,n) for a,n in Counter(side).items() if a>1)

cols = {}
def profile(side, W, K, reverse=False):
    a0 = side[0]
    factors = []
    for a,n in terms(side):
        col = cols.setdefault((a,n), [])
        stop = K*(a-a0+W)+1
        if len(col)<stop:
            col.extend(comb(a-1+u,a-1)**n for u in range(len(col),stop))
        factors.append((a-a0,col))
    out = []
    for k in range(K+1):
        size = k*W+1
        v = None
        for delta,col in factors:
            start = k*delta
            part = col[start:start+size]
            v = part if v is None else list(map(mul,v,part))
        if v is None:
            v = [1]*size
        if reverse:
            v.reverse()
        out.append(v)
    return out

@cache
def rows(d):
    result = []
    for i in range(d//2+1):
        r = [(-1)**(i-j)*comb(d+1,i-j) for j in range(i+1)]
        for j,old in enumerate(result):
            c = comb(d-2*j,i-j)
            for u,v in enumerate(old):
                r[u] -= c*v
        result.append(r)
    return result

def direct_certificate(f,b):
    # Independent height convention R=1, M=0, C=length on each path.
    d = 1+sum(a-1 for a in f+b)
    paths = [(a,e,n) for e,S in ((1,f),(-1,b)) for a,n in Counter(S).items()]
    L = [sum(prod(comb(k*a-e*z+a-1,a-1)**n for a,e,n in paths)
             for z in range(-k*b[0], k*f[0]+1)) for k in range(d+1)]
    h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)) for i in range(d+1)]
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(x*comb(d-2*j,i-j) for j,x in enumerate(g)))
    assert all(v==sum(x*comb(d-2*j,i-j) for j,x in enumerate(g)
                      if 0<=i-j<=d-2*j) for i,v in enumerate(h))
    return dict(R=1,M=0,forward=f,back=b,d=d,s=d,L=L,h=h,gamma=g)

start = monotonic()
grand = [0]*4
for d in range(21,D+1):
    K = d//2
    T = rows(d)
    count = mixed = has_zero = 0
    last = None
    for n in range((d-1)//2+1):
        m = d-1-n
        for a,F in sides[n].items():
            for b,B in sides[m].items():
                if n==m and a>b:
                    continue
                W = a+b
                FP = [(f, profile(f,W,K), f[0]!=f[-1]) for f in F]
                for j,back in enumerate(B):
                    BP = profile(back,W,K,reverse=True)
                    bm = back[0]!=back[-1]
                    limit = j+1 if n==m and a==b else len(FP)
                    for i in range(limit):
                        f, A, fm = FP[i]
                        L = list(map(sumprod,A,BP))
                        g = [sumprod(row,L[:len(row)]) for row in T]
                        if min(g)<0:
                            cert = direct_certificate(f,back)
                            assert cert["gamma"]==g
                            print("NEGATIVE",next(i for i,v in enumerate(g) if v<0),
                                  cert,flush=True)
                            raise SystemExit
                        count += 1
                        mixed += fm or bm
                        has_zero += 0 in g
                        last = (f,back,g)
    # Independent count of unordered presentations, independent of height code.
    sizes = [sum(map(len,row.values())) for row in sides]
    expected = sum(sizes[n]*sizes[d-1-n] if 2*n<d-1 else sizes[n]*(sizes[n]+1)//2
                   for n in range((d-1)//2+1))
    assert count==expected and direct_certificate(*last[:2])["gamma"]==last[2]
    stat = [count,mixed,count*K,has_zero]
    grand = [x+y for x,y in zip(grand,stat)]
    print("d=s",d,"(tested,mixed,coefficients i>0,has zero)",tuple(stat),
          "cumulative",tuple(grand),flush=True)
    if monotonic()-start>160:
        break
```
