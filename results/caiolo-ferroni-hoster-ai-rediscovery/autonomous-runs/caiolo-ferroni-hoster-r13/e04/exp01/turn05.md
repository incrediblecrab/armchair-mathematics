```python
from math import comb, floor
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Allow retained as well as deleted layers in the unbounded middle block.
# Write V = F_q^(r-1) + E + F_q. Partition proper flags by the image S
# of their largest member under projection onto E (empty flag: S=0).
# If S has b pivots, its inverse image is a compressed space of dimension
# r+b, and the middle retained mask D is read at just those b pivots.
# Subtract flags whose projection is proper in S. The original gamma is
# a nonnegative sum of the resulting weights, including one b=0 term.

@cache
def subtypes(b,D):
    ans = []
    for J in range((1<<b)-1):
        js = [i for i in range(b) if J>>i&1]
        c = len(js)
        d = sum(((D>>j)&1)<<i for i,j in enumerate(js))
        e = sum(js)-comb(c,2)
        ans.append(((1<<c)-1+d,e))
    return ans

def engine(r,q):
    R = r-1
    shift = (comb(r,2)+R*R)*q.bit_length()+6*r+16
    Z = 1<<shift
    P = [1,1]
    for k in range(2,r+1):
        P.append(P[-1]-Z*P[-2])
    pw = [q**i for i in range(r*r+1)]
    Q = [[1]]
    for j in range(1,2*r):
        Q.append([1]+[Q[-1][i-1]+pw[i]*Q[-1][i] for i in range(1,j)]+[1])
    mats = [None]
    for j in range(1,2*r):
        mats.append([[((-1)**(k-d+1)*P[k-d]*pw[j-k]*Q[j-1-d][k-1-d],
                       (-1)**(k-d+1)*P[k-d]*Q[j-d][k-d]) for d in range(k)]
                     for k in range(min(R,j)+1)])
    prefix = [[1]+[0]*R]
    for j in range(1,r):
        for B in range(1<<(j-1)):
            a = prefix[B]
            y = [0]*r
            for k in range(1,j+1):
                y[k] = sum(u*a[d]+v*y[d] for d,(u,v) in enumerate(mats[j][k]))
            prefix.append([x+t for x,t in zip(a,y)])

    def pull(w,j):
        out,z = list(w),list(w)
        for k in range(R,0,-1):
            for d,(u,v) in enumerate(mats[j][k]):
                out[d] += u*z[k]
                z[d] += v*z[k]
        return out

    fin = [(-1)**(r-d+1)*P[r-d-1] for d in range(r)]
    rows = []
    for b in range(r):
        f = [pull(fin,r+b)]
        for i in range(b-1,-1,-1):
            f = [v for a in f for v in (a,pull(a,r+i))]
        for D,a in enumerate(f):
            for idx,e in subtypes(b,D):
                w = rows[idx]
                a = [x-pw[e]*y for x,y in zip(a,w)]
            rows.append(a)
    return prefix,rows,shift

def weight(E,B,i,m):
    prefix,rows,k = E
    v = sum(x*y for x,y in zip(prefix[B],rows[i]))
    Z = 1<<k
    g = []
    for _ in range(m+1):
        c = ((v+Z//2)&(Z-1))-Z//2
        g.append(c)
        v = (v-c)>>k
    assert v==0
    return tuple(g)

def field(q):
    p = next(p for p in range(2,q+1) if q%p==0)
    while q%p==0:
        q//=p
    return q==1

def rational(a,b):
    lo,hi = a+(b-a)/4,b-(b-a)/4
    d = 1
    while floor(lo*d)+1 >= hi*d:
        d *= 2
    return Fraction(floor(lo*d)+1,d)

def probes(ts,m):
    return [[1]+[0]*m]+[
        [(-1)**(i+j)*t.numerator**i*t.denominator**(m-i) for i in range(m+1)]
        for j,t in enumerate(ts,1)]+[[0]*m+[1]]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

large = {5:[Fraction(3,2)],6:[Fraction(5,8)],7:[Fraction(1,2),Fraction(3)]}
finite, newton = Counter(), Counter()
misses = Counter()
first = {}
def miss(key, data):
    misses[key] += 1
    first.setdefault(key,data)

for r in (5,6,7):
    R,m = r-1,(r-1)//2
    size = (1<<r)-1
    for q in filter(field,range(2,64)):
        E = engine(r,q)
        gs = [weight(E,B,i,m) for B in range(1<<R) for i in range(size)]
        if any(min(g)<=0 for g in gs):
            idx = next(i for i,g in enumerate(gs) if min(g)<=0)
            miss(("finite coefficient",r),(q,divmod(idx,size),gs[idx]))
            continue
        roots = np.array([np.roots([c*(-q)**i/g[0] for i,c in reversed(list(enumerate(g)))])
                          for g in gs])
        if np.max(abs(roots.imag))>1.e-8:
            miss(("finite proposal complex",r),q)
            continue
        roots = np.sort(roots.real,axis=1)
        lo,hi = roots.max(axis=0)[:-1], roots.min(axis=0)[1:]
        if not all(lo<hi):
            miss(("finite proposal overlap",r),(q,lo,hi))
            continue
        ts = [rational(a,b) for a,b in zip(lo,hi)]
        ps = probes(ts,m)
        for idx,g in enumerate(gs):
            h = [q**i*c for i,c in enumerate(g)]
            if min(dot(h,p) for p in ps)<=0:
                miss(("finite exact sign",r),(q,divmod(idx,size),ts,g))
            else:
                finite[r] += 1
        if q==2:
            print("r",r,"q=2, common t for G(-q*t)",list(map(str,ts)),flush=True)

    # For q>=64 certify by forward differences at 64. Degree bound:
    # in dimension r+b, a flag at proper ranks [R] has q-degree at
    # most binom(r,2)+R*b. Omitting i isolated ranks <R lowers this
    # by i. Filtering by projection still selects a subset of flags
    # at each rank set; polynomiality follows from subspace subtraction.
    maxD = comb(r,2)+R*R
    es = [engine(r,q) for q in range(64,64+maxD+2)]
    ps = probes(large[r],m)
    for B in range(1<<R):
        for idx in range(size):
            b = (idx+1).bit_length()-1
            D = comb(r,2)+R*b
            vs = []
            for j in range(D+2):
                g = weight(es[j],B,idx,m)
                vs.append(tuple((64+j)**i*c for i,c in enumerate(g)))
            for pi,p in enumerate(ps):
                a = [dot(v,p) for v in vs]
                for k in range(D+1):
                    v = a[0]
                    newton[r,(v>0)-(v<0)] += 1
                    if v<0 or (not k and not v):
                        miss(("Newton sign",r),(B,b,idx-(1<<b)+1,pi,k,v))
                    a = [y-x for x,y in zip(a,a[1:])]
                assert a==[0],(r,b,B,idx,pi,a)
    print("finished rank",r,"finite certified",finite[r],"Newton signs",
          {s:newton[r,s] for s in (-1,0,1)},"misses",dict(misses),flush=True)

print("finite",sum(finite.values()),"Newton",sum(newton.values()),
      "exception counts",dict(misses),"first examples",first)
```
