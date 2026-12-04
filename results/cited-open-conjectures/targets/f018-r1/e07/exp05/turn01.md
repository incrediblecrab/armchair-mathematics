```python
from functools import cache
from itertools import product, combinations
from collections import Counter
from math import gcd, comb
from fractions import Fraction
from time import monotonic
import sys
import numpy as np

start = monotonic()
T = ((0,2),(2,4),(0,4),(4,6),(6,8),(4,8))
zero = (0,)*6
unit = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))

def cross(x,y):
    i,j = x
    k,l = y
    return i < k < j < l or k < i < l < j

@cache
def chord(i,j):
    if i > j:
        return chord(j,i)
    if j-i in (1,8):
        return {zero:1}
    if (i,j) in T:
        return {unit[T.index((i,j))]:1}
    h = next(h for h,z in enumerate(T) if cross((i,j),z))
    k,l = T[h]
    out = Counter()
    for x,y in ((k,l),(l,k)):
        for u,v in chord(i,x).items():
            for w,b in chord(j,y).items():
                key = tuple(u[q]+w[q]-(q == h) for q in range(6))
                out[key] += v*b
    return dict(out)

def ij(name):
    return int(name[0]),int(name[1])

assert chord(1,3) == {(-1,0,0,0,0,0):1, (0,-1,0,0,0,0):1, (-1,-1,1,0,0,0):1}
assert chord(1,8) == {(0,0,-1,0,0,1):1, (-1,1,-1,0,0,0):1, (-1,0,0,0,0,0):1}

def project(z,k):
    A,B,C,d,e,f = z
    return (A+B+C,d,e,f-k*A)

def factor(name,k,r,s,t):
    terms = [(project(z,k), (r.bit_length()-t.bit_length())*z[0]
                            +(s.bit_length()-t.bit_length())*z[1], v)
             for z,v in chord(*ij(name)).items()]
    emin = min(h for _,h,_ in terms)
    off = tuple(min(z[i] for z,_,_ in terms) for i in range(4))
    p = Counter()
    for z,h,v in terms:
        p[tuple(a-b for a,b in zip(z,off))] += v << (h-emin)
    div = gcd(*p.values())
    p = {z:v//div for z,v in p.items()}
    width = tuple(max(z[i] for z in p) for i in range(4))
    return off,width,p,sum(p.values())

U = (1<<64)-1
def mul(x,xmax,F):
    _,width,p,mass = F
    typ = np.uint64 if xmax*mass <= U else object
    if x.dtype != typ:
        x = x.astype(typ)
    y = np.zeros(tuple(a+b for a,b in zip(x.shape,width)), dtype=typ)
    for z,v in p.items():
        dest = tuple(slice(a,a+b) for a,b in zip(z,x.shape))
        y[dest] += x if v == 1 else x*v
    ymax = int(y.max())
    if typ is object and ymax <= U:
        y = y.astype(np.uint64)
    return y,ymax

def lift(k,names,powers,r,s,t,Y,j):
    copies = [name for name,p in zip(names,powers) for _ in range(p)]
    terms = [[(project(z,k),z[0],z[1],v) for z,v in chord(*ij(name)).items()]
             for name in copies]
    bounds = [[(0,0)]*4]
    for fac in terms:
        bounds.append([(lo+min(z[h] for z,_,_,_ in fac),
                        hi+max(z[h] for z,_,_,_ in fac))
                       for h,(lo,hi) in enumerate(bounds[-1])])
    @cache
    def fiber(m,y):
        if any(not lo <= a <= hi for a,(lo,hi) in zip(y,bounds[m])):
            return {}
        if m == 0:
            return {(0,0):1}
        out = Counter()
        for z,A,B,v in terms[m-1]:
            for (a,b),w in fiber(m-1,tuple(i-h for i,h in zip(y,z))).items():
                out[a+A,b+B] += v*w
        return out
    fibers = [fiber(len(terms),tuple(y+delta*(i==j) for i,y in enumerate(Y)))
              for delta in (-1,0,1)]
    lim = [sum(v*Fraction(r,t)**A*Fraction(s,t)**B for (A,B),v in f.items())
           for f in fibers]
    assert lim[1]**2 < lim[0]*lim[2]
    N = 1
    while True:
        n = (r+s+t)*N
        @cache
        def weight(A,B):
            i,b = r*N-A,s*N-B
            return comb(n,i)*comb(n-i,b) if min(i,b,n-i-b)>=0 else 0
        L,M,R = [sum(v*weight(A,B) for (A,B),v in f.items()) for f in fibers]
        if M*M < L*R:
            center = (r*N-n, s*N-(1-k)*n, t*N-k*n+Y[0],
                      Y[1],Y[2],k*r*N+Y[3])
            sys.set_int_max_str_digits(0)
            print("FINITE",dict(T=T, amplifier=("13","18")[k], n=n, N=N,
                  H=dict(zip(names,powers)), rst=(r,s,t), center=center,
                  direction=T[2+j], triple=(L,M,R)), flush=True)
            return
        N *= 2

class Found(Exception): pass
class Deadline(Exception): pass

def run(k,ratios):
    names = ("35","17","15","57","07") if not k else ("35","17","15","57","13")
    amp = ("13","18")[k]
    assert not any(cross(ij(x),ij(y)) for x,y in combinations((*names,amp),2))
    choices = (1,2,3,4) if not k else (1,2,4)
    dirs = (1,2,3) if not k else (0,)
    best = {j:None for j in dirs}
    Q = 256
    cutoff = {j:2048 for j in dirs}
    counts = {j:0 for j in dirs}
    cases = 0
    for r,s,t in ratios:
        fs = [factor(z,k,r,s,t) for z in names]
        def scan(x,xmax,powers):
            nonlocal cases
            cases += 1
            if cases % 32 == 1 and monotonic()-start > 248:
                raise Deadline
            for j in dirs:
                a = np.moveaxis(x,j,-1)
                if a.shape[-1] < 3:
                    continue
                l,m,b = a[...,:-2],a[...,1:-1],a[...,2:]
                pos = (l!=0)&(b!=0)
                counts[j] += int(np.count_nonzero(pos))
                # Rigorous exclusion using downward-rounded middle and
                # upward-rounded endpoints. Survivors use full Python integers.
                K = cutoff[j]
                if x.dtype == object or xmax.bit_length() <= 26:
                    mask = pos & ((m*m)*Q < (l*b)*K)
                else:
                    peak = np.maximum(np.maximum(l,b),m)
                    shift = np.minimum(np.uint64(xmax.bit_length()-26),
                              np.where(peak < (1<<26), 0,
                              np.where(peak < (1<<38),12,
                              np.where(peak < (1<<50),24,38))).astype(np.uint64))
                    lm = m >> shift
                    plus = (shift!=0)
                    mask = pos & (lm*lm*Q < ((l>>shift)+plus)*((b>>shift)+plus)*K)
                for idx in zip(*mask.nonzero()):
                    L,M,R = int(l[idx]),int(m[idx]),int(b[idx])
                    num,den = M*M,L*R
                    old = best[j]
                    if old is not None and num*old[1] >= den*old[0]:
                        continue
                    idx0 = list(map(int,idx[:-1]))
                    idx0.insert(j,int(idx[-1])+1)
                    Y = tuple(idx0[h] + sum(p*F[0][h] for p,F in zip(powers,fs))
                              for h in range(4))
                    g = gcd(num,den)
                    best[j] = (num//g,den//g,(r,s,t),powers,Y)
                    cutoff[j] = min(K,(Q*num+den-1)//den)
                    if num < den:
                        lift(k,names,powers,r,s,t,Y,j)
                        raise Found
        def walk(i,x,xmax,ps):
            if i == len(names):
                scan(x,xmax,ps)
                return
            for p in range(1,5):
                x,xmax = mul(x,xmax,fs[i])
                if p in choices:
                    walk(i+1,x,xmax,ps+(p,))
        walk(0,np.ones((1,1,1,1),np.uint64),1,())
        print(amp,(r,s,t),"cumulative",cases,counts,"minima",best,
              "seconds",round(monotonic()-start,1),flush=True)

ratios = sorted((z for z in product((1,2,4),repeat=3) if gcd(*z)==1),
                key=lambda z:(max(z),sum(z),z))
try:
    run(1,ratios)
    run(0,ratios)
except Found:
    pass
except Deadline:
    print("Time slice ended; only completed ratio batches above count.",flush=True)
```
