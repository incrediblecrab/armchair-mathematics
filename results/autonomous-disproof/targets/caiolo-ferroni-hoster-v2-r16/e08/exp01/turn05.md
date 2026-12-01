```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, factorial

def greedy(r,n,c,s,t,limit):
    # Two disjoint blocks with complementary caps, then actual hyperplane blocks.
    blocks = [(c,(1<<s)-1),(r-c,((1<<t)-1)<<s)]
    for J in combinations(range(n),r):
        X = sum(1<<j for j in J)
        if all((X&Y).bit_count() <= d-1 for d,Y in blocks):
            blocks.append((r-1,X))
            if len(blocks) == limit:
                break
    assert all((X&Y).bit_count() <= a+b-r
               for (a,X),(b,Y) in combinations(blocks,2))
    return blocks

def lattice(r,n,blocks):
    E = (1<<n)-1
    ext = {}
    bases = 0
    for J in combinations(range(n),r):
        B = sum(1<<j for j in J)
        if any((B&X).bit_count()>c for c,X in blocks):
            continue
        bases += 1
        I = B
        while True:
            ext[I] = ext.get(I,0)|B
            if not I:
                break
            I = (I-1)&B
    flats = {}
    for I,Eext in ext.items():
        F = I | (E^Eext)
        assert flats.setdefault(F,I.bit_count()) == I.bit_count()
    assert flats.pop(E) == r
    return bases,flats

def DH(r,flats):
    h = {F:[(-1)**(r-k-1)]*(r-k) for F,k in flats.items()}
    for G in sorted(flats,key=flats.get,reverse=True):
        F = G
        while F:
            F = (F-1)&G
            if F not in flats:
                continue
            d = flats[G]-flats[F]
            m = -(-1)**d
            for j,a in enumerate(h[G]):
                for i in range(d+1):
                    h[F][j+i] += m*a
    return tuple(h[0])

@cache
def cuts(r):
    coeff = {}
    for S in range(1<<(r-2)):
        if S&(S<<1):
            continue
        j = S.bit_count()
        T = S
        while True:
            coeff.setdefault(T,[0]*((r-1)//2+1))[j] += (-1)**(j-T.bit_count())
            if not T:
                break
            T = (T-1)&S
    return coeff

@cache
def hyper_contribution(r,n,c,s):
    h = r-1-c
    last = n-s-h
    g = [Q(0)]*((r-1)//2+1)
    for p in range(c,r):
        a = [1]*r
        a[p-1],a[-1] = s-c+1,last
        mult = factorial(s)//factorial(s-c+1)*factorial(h)*comb(p-1,c-1)
        for T,row in cuts(r).items():
            tot = 0
            den = 1
            for i,rate in enumerate(a):
                if i and T>>(i-1)&1:
                    tot = 0
                tot += rate
                den *= tot
            w = Q(mult*a[p-1]*a[-1],den)
            for j,z in enumerate(row):
                g[j] += w*z
    return tuple(g)

def expand(r,g):
    h = [0]*r
    for j,z in enumerate(g):
        for i in range(r-2*j):
            h[i+j] += z*comb(r-1-2*j,i)
    return tuple(h)

for params in [(5,13,2,5,5,16),(7,14,3,6,6,16),(8,14,4,6,6,16)]:
    r,n,*_ = params
    blocks = greedy(*params)
    nb,flats = lattice(r,n,blocks)
    types = Counter()
    for F,k in flats.items():
        if k != r-1:
            continue
        if F.bit_count()==k:
            types[r-1,r-1] += 1
        else:
            active = [(c,X) for c,X in blocks if (F&X).bit_count()>c]
            # Other caps may be exceeded in a large set in general, but not
            # inside a dependent proper hyperplane under the split bound.
            assert len(active)==1
            c,X = active[0]
            assert F&X == X and (F&~X).bit_count()==k-c
            types[c,X.bit_count()] += 1
    g = tuple(map(sum,zip(*(tuple(m*v for v in hyper_contribution(r,n,c,s))
                            for (c,s),m in types.items()))))
    assert all(v.denominator==1 for v in g)
    g = tuple(map(int,g))
    H = DH(r,flats)
    assert H == expand(r,g)
    print("r,n, explicit (cap,point-bitmask) blocks",r,n,blocks)
    print("bases, flats, hyperplanes by (c,s)",nb,len(flats)+1,dict(types))
    print("direct H*, grouped-flag gamma",H,g,flush=True)
```
