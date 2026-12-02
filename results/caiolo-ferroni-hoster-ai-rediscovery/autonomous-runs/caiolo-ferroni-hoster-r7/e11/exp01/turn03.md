```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
from operator import mul
from time import monotonic

# Extend the all-class-sizes certificate. For the ABC restriction, a lower
# flat is its cyclic part times a Boolean lattice on its coloops. The D
# elements contribute another Boolean factor below the truncation.
C = cache(comb)
T = 1 << 256
MASK = T-1
BITS = 6

@cache
def E(k):
    if k <= 1:
        return 1
    return E(k-1)-T*E(k-2)

@cache
def Bool(p):
    if not p:
        return 1
    return sum((-1)**(p-j+1)*C(p,j)*E(p-j)*Bool(j) for j in range(p))

def unpack(z,m):
    out = []
    for _ in range(m+1):
        a = ((z+T//2) & MASK)-T//2
        out.append(a)
        z = (z-a) >> 256
    assert z == 0
    return tuple(out)

def chart(slots, B):
    u,s,v,w = slots
    r = sum(slots)
    ref = (u+s+1, s+1 if B is None else B, s+v+1)
    base = (ref[0], s if B is None else B, ref[2], w)
    var = (True, B is None, True, True)
    def rk(a,b,c):
        return min(a+b+c,s+a+c,u+s+c,s+v+a,u+s+v)
    def options(n,cap):
        return sorted(set(range(min(n+1,cap))) | {n})

    flats = []
    for F in product(*(options(n,k) for n,k in zip(ref,(u+s,s,s+v)))):
        a,b,c = F
        k = rk(a,b,c)
        if ((a<ref[0] and rk(a+1,b,c)==k) or
            (b<ref[1] and rk(a,b+1,c)==k) or
            (c<ref[2] and rk(a,b,c+1)==k)):
            continue
        cyc = (a if a and rk(a-1,b,c)==k else 0,
               b if b and rk(a,b-1,c)==k else 0,
               c if c and rk(a,b,c-1)==k else 0)
        free = sum(F)-sum(cyc)
        assert k == rk(*cyc)+free
        flats.append((F,k,cyc,free))
    cores = {cyc for F,k,cyc,free in flats}
    assert ref in cores
    trans = {}
    for G in cores:
        entries = []
        for F,k,cyc,q in flats:
            if any(a>b for a,b in zip(F,G)):
                continue
            shift,mult = 0,1
            for i,(a,b) in enumerate(zip(F,G)):
                if a != b:
                    if var[i] and b == ref[i]:
                        shift += a << (BITS*i)
                    else:
                        mult *= C(b,a)
            entries.append((k,cyc,q,shift,mult))
        trans[G] = entries

    @cache
    def aug(G,p):
        if not any(G):
            return ((0,Bool(p)),)
        j = rk(*G)+p
        out = {}
        for k,cyc,q,shift,mult in trans[G]:
            for e in range(min(p,j-k-1)+1):
                gap = j-k-e
                scale = (-1)**(gap+1)*E(gap)*C(p,e)*mult
                for h,y in aug(cyc,q+e):
                    key = h+shift
                    out[key] = out.get(key,0)+scale*y
        return tuple((h,z) for h,z in out.items() if z)

    out = {}
    for k,cyc,q,shift,mult in trans[ref]:
        for e in range(r-k):
            gap = r-k-e
            scale = (-1)**(gap+1)*E(gap-1)*mult
            offs = shift+(e << (3*BITS))
            for h,y in aug(cyc,q+e):
                key = h+offs
                out[key] = out.get(key,0)+scale*y
    aug.cache_clear()

    for i in range(4):
        if not var[i]:
            continue
        new = {}
        unit = 1 << (i*BITS)
        for h,z in out.items():
            j = (h//unit)&63
            for a in range(min(j,base[i])+1):
                key = h-a*unit
                new[key] = new.get(key,0)+C(base[i],a)*z
        out = new
    # Unpacking is exact: each shifted coefficient is a difference of
    # orders < r in four coordinates. Each sampled matroid has n <= 8r;
    # |Gamma_i| <= 2^(2r) n^r by flag inclusion-exclusion and the bound
    # n^r on maximal chains. Thus 2^(6r)(8r)^r < T/2 for all ranks here.
    assert 2**(6*r)*(8*r)**r < T//2
    return {h:unpack(z,(r-1)//2) for h,z in out.items() if z}

assert chart((1,2,1,1),1)[0] == (48,650,339)
P = chart((1,2,1,1),None)
assert P[0] == (64,838,430)
assert tuple(a+b for a,b in zip(P[0],P[1<<BITS])) == (80,1024,519)
P = chart((1,6,1,2),None)
def spec(P,offsets):
    y = [0]*len(P[0])
    for h,vec in P.items():
        a = 1
        for i,k in enumerate(offsets):
            a *= C(k,(h>>(i*BITS))&63)
        for i,b in enumerate(vec):
            y[i] += a*b
    return y
assert spec(P,(1,65531,65536,0)) == [
    62419610787379806182385961932,31418584333787311438113076399932,
    840818883532240734169579577931311,3451906513156144608445644995331002,
    2035408608066040806695018703630764]

Q = Fraction
centers = {
    11: [Q(9,4096),Q(23,512),Q(1,4),Q(23,16)],
    12: [Q(17,16384),Q(7,256),Q(5,32),Q(11,16)],
    13: [Q(1,2048),Q(1,64),Q(3,32),Q(3,8),Q(2)],
    14: [Q(1,4096),Q(1,128),Q(1,16),Q(1,4),Q(1)]
}
start = monotonic()
for r,probes in centers.items():
    m = (r-1)//2
    groups = []
    for j,c in enumerate(probes,1):
        pts = [c] if r <= 12 else [c*Q(i,16) for i in range(8,33)]
        group = []
        for pt in pts:
            a,b = pt.numerator,pt.denominator
            group.append((pt,tuple((-1)**j*(-a)**i*b**(m-i) for i in range(m+1))))
        groups.append(group)
    assert all(A[-1][0] <= B[0][0] for A,B in zip(groups,groups[1:]))
    charts = polys = 0
    low0 = lowm = None
    for s in range(2,r-2):
        for u in range(1,r-s-1):
            for v in range(u,r-s-u):
                slots = (u,s,v,r-u-s-v)
                for B in [*range(s),None]:
                    P = chart(slots,B)
                    charts += 1
                    polys += len(P)
                    for h,g in P.items():
                        low0 = g[0] if low0 is None else min(low0,g[0])
                        lowm = g[-1] if lowm is None else min(lowm,g[-1])
                        if min(g[0],g[-1]) <= 0:
                            print("endpoint obstruction",slots,B,h,g,flush=True)
                            raise SystemExit
                        for j,group in enumerate(groups,1):
                            while group and sum(map(mul,g,group[0][1])) <= 0:
                                group.pop(0)
                            while len(group)>1 and sum(map(mul,g,group[-1][1])) <= 0:
                                group.pop()
                            if not group:
                                print("separator grid exhausted (not a root deficit)",
                                      slots,B,h,g,"gap",j,"after",charts,"charts",flush=True)
                                raise SystemExit
                        # The retained intervals are disjoint and their two endpoints
                        # have the prescribed signs. All m roots are already forced
                        # into the intervening gaps, so EVERY retained point works.
                    if monotonic()-start > 268:
                        print("partial rank",r,"through",slots,B,"charts",charts,
                              "polynomials",polys,"current probes",
                              [str(G[len(G)//2][0]) for G in groups],flush=True)
                        raise SystemExit
    print("complete rank",r,"charts",charts,"nonzero Newton polynomials",polys,
          "minimum endpoints",(low0,lowm),"common separator magnitudes",
          [str(G[len(G)//2][0]) for G in groups],flush=True)
```
