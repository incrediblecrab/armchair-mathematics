```python
from itertools import combinations, permutations
from functools import cache
from fractions import Fraction
from math import comb

def cuts(r):
    s = range(1, r-1)
    return [()] + [(i,) for i in s] + [(i,j) for i,j in combinations(s,2) if j-i > 1]

# Signed incidence inversion, with a forced stop at each requested rank.
# C[T,k] sums the absolute weighted flags ending at a rank-k flat.
def flag_table(ranks, lower, ts):
    n = len(ranks)
    rows, C = {}, {}
    for T in ts:
        j = T[-1] if T else 0
        prev = rows[T[:-1]] if T else None
        row = [0]*n
        sums = [0]*(max(ranks)+1)
        for f,k in enumerate(ranks):
            if k < j:
                continue
            if k == j:
                row[f] = prev[f] if T else 1
            else:
                row[f] = -sum(map(row.__getitem__, lower[f]))
            v = (-1)**k * row[f]
            assert v >= 0
            sums[k] += v
        rows[T], C[T] = row, sums
    return C

def incidence(flats):
    flats = sorted(flats)
    ranks = [k for k,m in flats]
    masks = [m for k,m in flats]
    lower = [[a for a in range(b) if ranks[a] < k and masks[a]&m == masks[a]]
             for b,(k,m) in enumerate(flats)]
    return ranks, lower

def direct(flats,r):
    ts = cuts(r)
    C = flag_table(*incidence(flats), ts)
    return {T:C[T][r] for T in ts}

def measures(B,r):
    A = B[()]
    pairs = [T for T in cuts(r) if len(T)==2]
    g1 = sum(B[i,]-A for i in range(1,r-1))
    g2 = sum(B[i,j]-B[i,]-B[j,]+A for i,j in pairs)
    m = tuple(B[i,]*B[j,]-A*B[i,j] for i,j in pairs)
    return (A,g1,g2), m, g1*g1-4*A*g2

def show(name,B,r):
    g,m,D = measures(B,r)
    print(name, "A,Bi,Bij in cut order:", tuple(B[T] for T in cuts(r)),
          "gamma:",g,"pair margins:",m,"D:",D,flush=True)

def partition_flats(r):
    partitions = [(1,)]
    for v in range(1,r+1):
        bit = 1<<v
        partitions = [q for p in partitions for q in
                      [p+(bit,)]+[p[:a]+(p[a]|bit,)+p[a+1:] for a in range(len(p))]]
    edges = [1<<i | 1<<j for i,j in combinations(range(r+1),2)]
    return [(r+1-len(p), sum(1<<i for i,e in enumerate(edges)
                             if any(b&e == e for b in p))) for p in partitions]

def bicircular_flats(r):
    n = 2*r
    def rk(mask):
        p = list(range(r))
        def find(a):
            while a != p[a]:
                a = p[a]
            return a
        E = [i//2 for i in range(n) if mask>>i&1]
        for a in E:
            p[find(a)] = find((a+1)%r)
        v,e = [0]*r,[0]*r
        for a in range(r):
            v[find(a)] += 1
        for a in E:
            e[find(a)] += 1
        return sum(map(min,v,e))
    rank = [rk(m) for m in range(1<<n)]
    return [(k,m) for m,k in enumerate(rank)
            if all(m>>i&1 or rank[m|1<<i]>k for i in range(n))]

for r in (5,6):
    n = r+3
    uniform = [(m.bit_count(),m) for m in range(1<<n) if m.bit_count()<r]
    show("U(%d,%d)"%(r,n),direct(uniform+[(r,(1<<n)-1)],r),r)
    show("partition rank %d"%r,direct(partition_flats(r),r),r)
    show("bicircular doubled %d-cycle"%r,direct(bicircular_flats(r),r),r)

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m -= t

# Binary subspaces represented by a bit for every vector, including zero.
def spans(d, pointmask):
    level = {1}
    result = []
    for k in range(d+1):
        result.extend((k,w) for w in sorted(level))
        nxt = set()
        for w in level:
            rem = pointmask & ~w
            if not rem:
                continue
            el = tuple(bits(w))
            while rem:
                a = (rem & -rem).bit_length()-1
                u = w | sum(1<<(a^x) for x in el)
                nxt.add(u)
                rem &= ~u
        level = nxt
    return sorted(result)

@cache
def rank2(m):
    basis = {}
    for a in bits(m):
        while a:
            j = a.bit_length()
            if j not in basis:
                basis[j] = a
                break
            a ^= basis[j]
    return len(basis)

@cache
def gaussian(n,k,q):
    if k==0 or k==n:
        return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)

@cache
def prodq(k,q):
    return 1 if k==0 else (q**k-1)*prodq(k-1,q)

# First flat outside infinity has affine dimension h. An intermediate
# internal flat of rank k contributes prod_{a=1}^{h-k}(q^a-1)
# to the absolute cross-block Mobius entry.
def lift(C,d,q):
    r = d+1
    B = {}
    for T in cuts(r):
        total = 0
        for s in range(len(T)+1):
            P,Q = T[:s],T[s:]+(r,)
            h = Q[0]-1
            u = q**(d-h)
            for a,b in zip(Q,Q[1:]):
                u *= gaussian(r-a,b-a,q)*q**comb(b-a,2)
            for k in range(P[-1] if P else 0,h+1):
                total += C[P][k]*gaussian(d-k,h-k,q)*prodq(h-k,q)*u
        B[T] = total
    return B

# All unions of coordinate subspaces containing every coordinate point,
# modulo permutations of the coordinates. A facet is a support bitmask.
def coord_reps(d):
    N = 1<<d
    masks = sorted((x for x in range(N) if x.bit_count()>=2),
                   key=lambda x:(x.bit_count(),x))
    seed = 1 | sum(1<<(1<<i) for i in range(d))
    perms = [[sum(1<<p[i] for i in bits(x)) for x in range(N)]
             for p in permutations(range(d))]
    seen = set()
    def gen(at,m):
        if at==len(masks):
            if m not in seen:
                for p in perms:
                    seen.add(sum(1<<p[x] for x in bits(m)))
                yield m
            return
        x = masks[at]
        yield from gen(at+1,m)
        if all(m>>(x^(1<<i))&1 for i in bits(x)):
            yield from gen(at+1,m|1<<x)
    for m in gen(0,seed):
        fac = tuple(x for x in bits(m) if not any(
            not (x>>i&1) and m>>(x|1<<i)&1 for i in range(d)))
        yield m,fac

for d in (4,5):
    r,q = d+1,2
    N = 1<<d
    entire = (1<<N)-1
    spaces = spans(d,entire)
    ranks,low = incidence(spaces)
    ts = cuts(r)
    pairs = [T for T in ts if len(T)==2]
    best, failures = {}, []
    reps = 0
    for m,fac in coord_reps(d):
        ids = [a for a,(k,w) in enumerate(spaces) if rank2(w&m)==k]
        pos = {a:j for j,a in enumerate(ids)}
        lower = [[pos[b] for b in low[a] if b in pos] for a in ids]
        C = flag_table([ranks[a] for a in ids],lower,ts)
        B = lift(C,d,q)
        g,M,D = measures(B,r)
        reps += 1
        metrics = {"D":D, "D/g1^2":Fraction(D,g[1]**2)}
        for T,v in zip(pairs,M):
            metrics["margin"+str(T)] = v
            metrics["relative"+str(T)] = Fraction(v,B[T[0],]*B[T[1],])
        for key,val in metrics.items():
            entry = (val,fac,g,M,D)
            if key not in best or entry < best[key]:
                best[key] = entry
        if min(M)<0 or D<0:
            failures.append((fac,g,M,D))
        if all(x.bit_count()==1 for x in fac):
            # Independent check on the whole ambient lattice; no lift formula.
            E = (entire<<N) | m
            check = direct(spans(r,E),r)
            assert check==B,(check,B)
            show("binary affine + infinity basis rank %d"%r,B,r)
    print("binary coordinate-union rank",r,"coordinate-permutation orbits",reps,
          "failures",len(failures),flush=True)
    for key,item in best.items():
        print(key, "minimum, facets, gamma, margins, D:",item)
    print("first failures:",failures[:5],flush=True)
```
