```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, prod
from operator import mul
from random import Random
from time import monotonic

try:
    from math import sumprod
except ImportError:
    def sumprod(x, y):
        return sum(map(mul, x, y))

start = monotonic()

@cache
def binrow(n):
    return tuple(comb(n,j) for j in range(n+1))

@cache
def signs(d):
    return tuple((-1)**j*x for j,x in enumerate(binrow(d+1)))

def numerator(d,L):
    row = signs(d)
    return [sumprod(row[:i+1],L[i::-1]) for i in range(len(L))]

def from_h(s,h):
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(x*binrow(s-2*j)[i-j] for j,x in enumerate(g)))
    return tuple(g)

def direct(R,f,b):
    d = 1+sum(a-1 for a in f+b)
    s = d+1-R
    M = -f[0]
    arcs = [(a,e,(a+e*M)//R,n) for e,S in ((1,f),(-1,b))
            for a,n in Counter(S).items()]
    assert all(R*C==a+e*M for a,e,C,n in arcs)
    W = (f[0]+b[0])//R
    L = [sum(prod(comb(k*C-e*z+a-1,a-1)**n for a,e,C,n in arcs)
             for z in range(-k*W,1)) for k in range(d+1)]
    h = numerator(d,L)
    g = from_h(s,h)
    assert h == [sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)
                     if 0<=i-j<=s-2*j) for i in range(d+1)]
    return dict(R=R,M=M,forward=f,back=b,d=d,s=s,L=L,h=h[:s+1],gamma=g)

# At W=1 with uniform lengths on each side, the two height profiles
# convolve. Their h* numerators multiply. A singleton side has numerator
# 1 at EVERY length, as does a direct arc, so this check has no index cap.
bound = 96
nf = nc = with_zero = 0
for a in range(2,bound+2):
    for p in range(2,2+bound//(a-1)):
        s = (a-1)*(p-1)
        d = (a-1)*p
        L = [comb(k+a-1,a-1)**p for k in range(d+1)]
        h = numerator(d,L)
        assert h == h[:s+1][::-1] + [0]*(d-s)
        g = from_h(s,h)
        if min(g)<0:
            print("NEGATIVE uniform factor",direct(a+1,(a,)*p,(1,)),flush=True)
            raise SystemExit
        nf += 1
        nc += len(g)-1
        with_zero += 0 in g
print("W=1 uniform factors through degree",bound,
      "(factors, nonconstant gamma coefficients, factors with zero)",(nf,nc,with_zero),
      flush=True)

@cache
def terms(side):
    return tuple((a,n) for a,n in Counter(side).items() if a>1)

cols = {}
def profile(side,R,W,K,reverse=False):
    factors = []
    for a,n in terms(side):
        delta = (a-side[0])//R
        col = cols.setdefault((a,n),[])
        stop = K*(delta+W)+1
        if stop>len(col):
            col.extend(comb(a-1+u,a-1)**n for u in range(len(col),stop))
        factors.append((delta,col))
    out = []
    for k in range(K+1):
        size = k*W+1
        v = None
        for delta,col in factors:
            lo = k*delta
            part = col[lo:lo+size]
            v = part if v is None else list(map(mul,v,part))
        if v is None:
            v = [1]*size
        if reverse:
            v.reverse()
        out.append(v)
    return out

# Fill the intermediate-index, width > 1, high-dimensional gap in the
# stress tests. Require genuinely different lengths on at least one side.
rng = Random(422901)
for R in (2,3,4,5,7,8,12,16,24,32,48):
    cases = set()
    while len(cases)<80:
        W = rng.randint(2,min(12,150//R))
        a = rng.randrange(1,R*W)
        S = [[a],[R*W-a]]
        budget = rng.randint(max(66,R*W-1),168)-(R*W-1)
        bias = rng.choice((1,4,16))
        while budget:
            choices = [(i,side[0]+j*R) for i,side in enumerate(S)
                       for j in (0,0,1,1,2,4,8) if 1<=side[0]+j*R-1<=budget]
            if not choices:
                break
            i,ell = rng.choices(choices,[bias if i==0 else 1 for i,_ in choices])[0]
            n = min(budget//(ell-1),rng.choice((1,1,2,4,8,16)))
            S[i].extend([ell]*n)
            budget -= n*(ell-1)
        f,b = sorted(tuple(sorted(side)) for side in S)
        if 1+sum(a-1 for a in f+b)>65 and (f[0]!=f[-1] or b[0]!=b[-1]):
            cases.add((f,b))
    stat = Counter()
    for f,b in sorted(cases):
        d = 1+sum(a-1 for a in f+b)
        s = d+1-R
        W = (f[0]+b[0])//R
        K = s//2
        L = list(map(sumprod,profile(f,R,W,K),profile(b,R,W,K,True)))
        g = from_h(s,numerator(d,L))
        if min(g)<0:
            print("NEGATIVE",next(i for i,v in enumerate(g) if v<0),
                  direct(R,f,b),flush=True)
            raise SystemExit
        stat["tested"] += 1
        stat["coeff_i>0"] += K
        stat["has_zero"] += 0 in g
        stat["max_d"] = max(stat["max_d"],d)
    print("mixed width>1 stress R",R,dict(stat),flush=True)
    cols.clear()
    terms.cache_clear()

# With shortest lengths a,b and extra-path internal-vertex cost E,
# s=(W-1)R+E. Thus R>s forces W=1 and uniformity on each side:
# a longer path than its side's minimum would alone cost >=R.
# The uniform-factor calculation handles these arbitrarily large R.
# For s<=31 and 2<=R<=s, turn 2 already reaches d=s+R-1.
# Extend the remaining R=1 frontier in complete consecutive layers.
def parts(n,lo=1):
    if n==0:
        yield ()
    for v in range(lo,n+1):
        for p in parts(n-v,v):
            yield (v+1,)+p

sides = []
for n in range(31):
    row = defaultdict(list)
    for p in parts(n):
        if p:
            row[p[0]].append(p)
        row[1].append((1,)+p)
    sides.append(row)

for d in (29,30,31):
    K = d//2
    T = []
    for i in range(K+1):
        row = list(signs(d)[:i+1][::-1])
        for j,old in enumerate(T):
            c = comb(d-2*j,i-j)
            for u,x in enumerate(old):
                row[u] -= c*x
        T.append(row)
    count = mixed = zero = 0
    last = None
    for n in range((d-1)//2+1):
        m = d-1-n
        for a,F in sides[n].items():
            for b,B in sides[m].items():
                if n==m and a>b:
                    continue
                if monotonic()-start>272:
                    print("partial R=1 layer",d,"tested",count,"with_zero",zero,flush=True)
                    raise SystemExit
                W = a+b
                FP = [(f,profile(f,1,W,K),f[0]!=f[-1]) for f in F]
                for j,back in enumerate(B):
                    BP = profile(back,1,W,K,True)
                    bm = back[0]!=back[-1]
                    limit = j+1 if n==m and a==b else len(FP)
                    for i in range(limit):
                        f,A,fm = FP[i]
                        L = list(map(sumprod,A,BP))
                        g = [sumprod(r,L[:len(r)]) for r in T]
                        if min(g)<0:
                            cert = direct(1,f,back)
                            assert cert["gamma"]==tuple(g)
                            print("NEGATIVE",next(i for i,v in enumerate(g) if v<0),
                                  cert,flush=True)
                            raise SystemExit
                        count += 1
                        mixed += fm or bm
                        zero += 0 in g
                        last = (f,back,g)
    sz = [sum(map(len,row.values())) for row in sides]
    assert count==sum(sz[n]*sz[d-1-n] if 2*n<d-1 else sz[n]*(sz[n]+1)//2
                      for n in range((d-1)//2+1))
    assert direct(1,*last[:2])["gamma"]==tuple(last[2])
    print("complete R=1 d=s",d,"(tested,mixed,coeff_i>0,has_zero)",
          (count,mixed,count*K,zero),flush=True)
```
