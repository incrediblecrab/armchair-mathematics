```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb

def canon(c):
    (a,A),(b,B),(d,D) = sorted(((c[1],c[6]),(c[2],c[5]),(c[4],c[3])))
    return (c[0],a,b,D,d,B,A,c[7],c[8])

def dim(c):
    return sum(c)+c[8]

def dims(c):
    o,a,b,ab,d,ad,bd,t,e = c
    return (a+ab+ad+t+e,b+ab+bd+t+e,d+ad+bd+t+e),(bd+t,ad+t,ab+t)

@cache
def points(c):
    u,p = dims(c)
    return (1<<dim(c))-sum(1<<j for j in u)+sum(1<<j for j in p)-(1<<c[7])

def cores():
    out = set()
    def visit(c,b):
        if len(c)==9:
            if max(b)<=2:
                out.add(canon(c))
            return
        i = len(c)
        if i==7:
            visit(c+(0,),b)
            return
        cost = (1,1,1) if i==8 else tuple(int(not i&k) for k in (1,2,4))
        for v in range(1+min(s for s,h in zip(b,cost) if h)):
            visit(c+(v,),tuple(s-v*h for s,h in zip(b,cost)))
    visit((),(4,4,4))
    return sorted(out)

@cache
def delta(s,l):
    a = l
    for m in range(8):
        if (s>>m)&1:
            a |= m
    tr = (s>>7)&1
    h = 7 if tr else sum(i for i in (1,2,4) if (s>>(7^i))&1)
    rel = h | (7 if l==7 else (7^l) if l else 0)
    k = min(2,rel.bit_count())
    da,db,dd = (int(bool(a&i)) for i in (1,2,4))
    A,B,D = (int(bool(h&i)) for i in (1,2,4))
    de = A+B+D-tr-k
    return (-1+a.bit_count()-k,-da+B+D-tr-de,-db+A+D-tr-de,-D+tr,
            -dd+A+B-tr-de,-B+tr,-A+tr,-tr,de)

@cache
def hyper(c):
    supp = [(0,1)]
    for j,v in enumerate(c[:8]):
        if v:
            w = (1<<v)-1
            supp += [(s|(1<<j),k*w) for s,k in supp]
    a = (1<<c[8])-1
    lines = [(0,1)]+([(3,a),(5,a),(6,a)] if a else [])
    if a>1:
        lines.append((7,a*(a-1)))
    out = Counter()
    for s,k in supp:
        for l,v in lines:
            if s or l:
                t = canon(tuple(i+j for i,j in zip(c,delta(s,l))))
                assert min(t)>=0 and dim(t)+1==dim(c)
                out[t] += k*v
    assert sum(out.values())==(1<<dim(c))-1
    return tuple(out.items())

@cache
def spanned(c):
    return all(points(h)<points(c) for h,k in hyper(c))

# All evaluated spaces have n<=24. Even the absolute chain expansion
# is bounded coefficientwise by 2^(n(n+1)/2+2n) (saturate a flag,
# select ranks, and bound the l1 norm of its polynomial weight).
X = 1<<384
geom = [(X**(k+1)-1)//(X-1) for k in range(25)]

@cache
def sums(c):
    n = dim(c)
    if n==0:
        return (1,)
    acc = [0]*(min(11,n-1)+1)
    for h,m in hyper(c):
        for j,v in enumerate(sums(h)):
            acc[j] += m*v
    for j,v in enumerate(acc):
        acc[j],rem = divmod(v,(1<<(n-j))-1)
        assert not rem
    if n<=11:
        f = sum((-1)**(n-j-1)*geom[n-j]*v for j,v in enumerate(acc)) if spanned(c) else 0
        acc.append(f)
    return tuple(acc)

def gamma(c,r):
    R = r-1
    y = sum((-1)**(R-j)*geom[R-j]*v for j,v in enumerate(sums(c)[:r]))
    h = []
    for _ in range(r):
        y,a = divmod(y,X)
        h.append(a)
    assert y==0 and h==h[::-1] and h[0]>0
    g = []
    for j in range(R//2+1):
        g.append(h[j]-sum(v*comb(R-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

@cache
def gb(n,k):
    if k==0 or k==n:
        return 1
    return gb(n-1,k-1)+(1<<k)*gb(n-1,k)

# Append F_2^m to the common intersection. Sort flags by the image
# of their largest proper flat in F_2^m (empty flag: zero image).
# Within the inverse image of a specified i-space these counts are
# independent of m. The flag formula is linear with fixed rank r.
# Consequently G_m=sum_i [m choose i]_2 W_i exactly, for EVERY m,
# and i<=r-1. Interpolation merely computes these intrinsic weights.
def weights(core,r):
    R = r-1
    t0 = max(8,r,dim(core))-dim(core)
    w = []
    for m in range(R+2):
        c = core[:7]+(t0+m,core[8])
        assert dim(c)<=24 and spanned(c)
        g = gamma(c,r)
        p = tuple(a-sum(gb(m,i)*v[j] for i,v in enumerate(w))
                  for j,a in enumerate(g))
        if m==R+1:
            assert not any(p)
        else:
            w.append(p)
    return w

def ev(p,t):
    a,b = t.numerator,t.denominator
    v,den = p[-1],1
    for c in p[-2::-1]:
        den *= b
        v = den*c-a*v
    return v

grid = sorted({Fraction(j,16)*Fraction(2)**e for e in range(-13,10) for j in range(16,32)})
def separators(pp,d):
    if not all(p[0]>0 and p[-1]>0 for p in pp):
        return None
    sep = []
    for t in grid:
        s = (-1)**(len(sep)+1)
        if all(s*ev(p,t)>0 for p in pp):
            sep.append(t)
            if len(sep)==d-1:
                return tuple(sep)
    return None

seeds = cores()
assert len(seeds)==367
for r in range(7,13):
    d = (r-1)//2
    blocks = [[p for p in weights(c,r) if any(p)] for c in seeds]
    pp = [p for block in blocks for p in block]
    s = separators(pp,d)
    print("rank, cores, nonzero weights, zero weights, shared separator magnitudes:",
          r,len(seeds),len(pp),r*len(seeds)-len(pp),
          tuple(map(str,s)) if s else None,flush=True)
    if s is None:
        missing = [c for c,block in zip(seeds,blocks) if separators(block,d) is None]
        print("cores also lacking individual separator certificates:",len(missing),
              "first three:",missing[:3],flush=True)
```
