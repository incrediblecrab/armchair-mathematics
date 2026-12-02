```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, combinations, permutations, product
from math import prod
import numpy as np

def rot(x,j):
    j %= 7
    return ((x << j) | (x >> (7-j))) & 127

def unions(v):
    u = [0]*128
    for j in range(7):
        z = 1 << j
        u[z:2*z] = [x | v[j] for x in u[:z]]
    return u

R = [a for a in range(1,127) if min(rot(a,j) for j in range(7)) == a]
U,Q,D = {},{},{}
for a in R:
    u = unions([rot(a,j) for j in range(7)])
    U[a] = np.array([(v & ~a).bit_count() for v in u],dtype=np.int64)
    Q[a] = tuple((a & ~rot(u[11],h)).bit_count() for h in range(7))
    D[a] = (u[11] & ~a).bit_count()

sign = np.array([(-1)**i.bit_count() for i in range(128)],dtype=np.int64)
@lru_cache(None)
def sec(t,dist):
    return prod(1-F(1,1 << max(t,x-t)) for x in dist)

def screen(aa):
    r = len(aa)
    q = tuple(map(sum,zip(*(Q[a] for a in aa))))
    M0 = sum(1<<j for j in range(7) if q[j])
    e = sum(U[a] for a in aa)
    dist = tuple(int(e[1<<i]) for i in range(7))
    assert max(dist) <= 3*r
    d0 = sum(D[a] for a in aa)
    fail = sign * np.left_shift(np.int64(1),7*r-e)
    for j in range(7):
        v = fail.reshape(-1,2,1<<j)
        v[:,1,:] += v[:,0,:]
    worst = F(0)
    M = M0
    while M:
        bad = [j for j in range(7) if M>>j&1]
        qgain = sum(1-F(1,1<<q[h]) for h in bad)
        num = max(int(fail[127 ^ sum(1<<((h-j)%7) for j in bad)]) for h in bad)
        worst = max(worst,qgain*(1<<(7*r))/num)
        M = (M-1)&M0
    cap = {}
    for t in range(1,9):
        b = worst/sec(t,dist)
        if b <= (1 << max(t,d0)):
            continue
        cap[t] = ((b.numerator-1)//b.denominator).bit_length()-1
    # At t>=8 all seven minimum-distance bounds are >=8, and d>=t.
    assert 8 not in cap and sec(8,dist) == (1-F(1,256))**7
    return cap

def configs(aa):
    # Rows are H-cosets. X=B and Y=B+s have identical multisets of
    # partial-row necklaces. Allow arbitrary matchings, even unrealizable ones.
    r = len(aa)
    I = tuple(range(r))
    for k in range(r+1):
        for xi in combinations(I,k):
            ux = [i for i in I if i not in xi]
            for yi in permutations(I,k):
                uy = [i for i in I if i not in yi]
                for xf in product((0,127),repeat=r-k):
                    for yf in set(permutations(xf)):
                        # As t<7 there can be no (0,127) or (127,0) row.
                        # Therefore the two unmatched full-row counts agree.
                        base = [(aa[i],v) for i,v in zip(ux,xf)]
                        base += [(v,aa[i]) for i,v in zip(uy,yf)]
                        for js in product(range(7),repeat=k):
                            yield tuple(sorted(base + [
                                (aa[i],rot(aa[j],z)) for i,j,z in zip(xi,yi,js)]))

@lru_cache(None)
def coeff(p):
    y = np.arange(16384,dtype=np.int32)
    orb = np.zeros(16384,dtype=bool)
    star = (y & 1) != 0
    for h in range(7):
        k = rot(11,h) | (1 << (7+h))
        ph = rot(p&127,h) | (rot(p>>7,h)<<7)
        orb |= (y & k) == k
        star &= (y & ph) != 0
    c = (orb | star).astype(np.int32)
    for j in range(14):
        v = c.reshape(-1,2,1<<j)
        v[:,1,:] -= v[:,0,:]
    ix = np.flatnonzero(c)
    return ix&127, ix>>7, c[ix]

def count(rows,cap):
    n = 7*len(rows)
    def shifts(side):
        return [sum(rot(row[side],j) << (7*i) for i,row in enumerate(rows))
                for j in range(7)]
    X,Y = shifts(0),shifts(1)
    b = X[0]
    t = min((v & ~b).bit_count() for v in Y)
    if t not in cap:
        return
    a = X[0] | X[1] | X[3] | Y[0]
    d = (a & ~b).bit_count()
    if d > cap[t]:
        return
    p = sum(1<<j for j,v in enumerate(X+Y) if (v & a) == v)
    if (p & 127) == 127:
        return
    lo,hi,c = coeff(p)
    u = np.array(unions(X),dtype=np.int64)[lo] | np.array(unions(Y),dtype=np.int64)[hi]
    pc = np.zeros(len(u),dtype=np.int32)
    for j in range(len(rows)):
        pc += pop[(u >> (7*j)) & 127]
    hist = np.zeros(n+1,dtype=np.int64)
    np.add.at(hist,pc,c)
    N = sum(int(z) << (n-j) for j,z in enumerate(hist))
    target = 1 << (n-b.bit_count())
    return t,d,N,target,p

pop = np.array([x.bit_count() for x in range(128)],dtype=np.int32)
for r in range(1,5):
    ct,tc,status = Counter(),Counter(),Counter()
    best,win = {},[]
    for aa in combinations_with_replacement(R,r):
        cap = screen(aa)
        if not cap:
            continue
        ct["profiles"] += 1
        tc.update(cap.keys())
        assert max(cap) < 7
        for rows in set(configs(aa)):
            ct["reduced_configurations"] += 1
            q = count(rows,cap)
            if q is None:
                continue
            t,d,N,T,p = q
            ct["exact_Mobius_counts"] += 1
            status[(N>T)-(N<T)] += 1
            ratio = F(N,T)
            for label,ok in (("all",True),("strict",N<T),
                             ("partial_size_at_least_four",sum(a.bit_count() for a in aa)>=4)):
                if ok and (label not in best or ratio > best[label][0]):
                    best[label] = ratio,rows,q
            if N>T:
                win.append((aa,rows,q))
    print("r",r,dict(ct),"profiles by t",dict(tc),"sign counts",dict(status),
          "best",best,"abstract wins",win[:8],flush=True)
```
