```python
from math import comb, prod
from functools import cache
from itertools import product, combinations
from sympy import primerange

@cache
def gaussian(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return gaussian(q, n-1, k-1) + q**k * gaussian(q, n-1, k)

def ranks(mask):
    return [i+1 for i in range(5) if mask >> i & 1]

def gamma(flags):
    beta = flags[:]
    for i in range(5):
        for mask in range(32):
            if mask >> i & 1:
                beta[mask] -= beta[mask ^ (1 << i)]
    return tuple(sum(beta[31 ^ s] for s in range(16)
                     if not (s & (s << 1)) and s.bit_count() == d)
                 for d in range(3))

@cache
def base(q, j):
    flags = [1]
    points = gaussian(q, 6, 1)
    for mask in range(1, 32):
        rr = ranks(mask)
        gaps = [b-a for a,b in zip([0]+rr, rr)]
        count = 0
        for inc in product(*(range(g+1) for g in gaps)):
            if sum(inc) > j:
                continue
            unused, free, dims, ways = j, 0, [], 1
            for r, e in zip(rr, inc):
                ways *= comb(unused, e)
                unused -= e
                free += e
                dims.append(r-free)
            core = prod(gaussian(q, big, small)
                        for big,small in zip(dims[1:]+[6], dims))
            if 1 in dims:
                assert core % points == 0
                core -= core // points  # Only the one-dimensional flat p disappears.
            count += ways * core
        flags.append(count)
    return gamma(flags)

def subset_flags(n, rr):
    return prod(comb(big, small) for big,small in zip(rr[1:]+[n], rr))

def loss(h):
    delta = [0]*32
    for mask in range(16, 32):
        lower = ranks(mask)[:-1]
        delta[mask] = comb(h,5)*subset_flags(5,lower) - subset_flags(h,lower)
    return gamma(delta)

assert (loss(6), loss(7)) == ((1,52,136),(6,270,634))
print("block losses", loss(6), loss(7))

def interpolate(q):
    diffs = [base(q,j) for j in range(6)]
    coeff = []
    while diffs:
        coeff.append(diffs[0])
        diffs = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(diffs,diffs[1:])]
    def evaluate(j):
        return tuple(sum(comb(j,i)*row[d] for i,row in enumerate(coeff)) for d in range(3))
    assert all(evaluate(j) == base(q,j) for j in (7,53))
    return evaluate

def disc(a,b,c,l,m):
    return (b-52*l+42*m)**2 - 4*(a-l)*(c-136*l+182*m)

def optimum(a,b,c,L,M):
    best = None
    for r in range(min(125,L)+1):
        end = (L-r)//126
        # Each line is (slope, intercept) in s=(l-r)/126.
        h = (26*a-3*b+130*r+63)//126
        lines = [(0,0),(130,h),(21,r//6),(0,M)]
        candidates = {0,end}
        def near(num,den):
            t = num//den
            for s in (t,t+1):
                if 0 <= s <= end:
                    candidates.add(s)
        for (u,v),(w,z) in combinations(lines,2):
            if u != w:
                near(z-v,u-w)
        for u,v in lines:
            B,C = b-52*r+42*v, c-136*r+182*v
            dB,dC = -52*126+42*u, -136*126+182*u
            Q = dB*dB + 504*dC
            P = 2*B*dB - 4*((a-r)*dC-126*C)
            assert Q > 0
            near(-P,2*Q)
        for s in candidates:
            l = r+126*s
            m = max(0,min(h+130*s,l//6,M))
            rec = (disc(a,b,c,l,m),l,m)
            if best is None or rec < best:
                best = rec
    return best

def small_only(a,b,c,L):
    n = (104*b-544*a-4*c)//4320
    return min(disc(a,b,c,max(0,min(L,l)),0) for l in (n,n+1))

for q in (3,5,11,31):
    ev = interpolate(q)
    if q == 11:
        assert disc(*ev(0),0,0) == 978707568115455054895809102400
    records, negative, improved = [], [], []
    coeffmins = [None]*3
    types = {}
    for j in map(int,primerange(7,2004)):
        if 2*j > gaussian(q,6,1)-1:
            break
        a,b,c = ev(j)
        L,M = comb(j,5),comb(j,6)//j
        assert j*M == comb(j,6)
        D,l,m = optimum(a,b,c,L,M)
        k = l-6*m
        if j in (7,11):
            assert D == min(disc(a,b,c,i,n) for i in range(L+1)
                            for n in range(min(M,i//6)+1))
        for i,v in enumerate((a-L,b-52*L,c-136*L)):
            coeffmins[i] = v if coeffmins[i] is None else min(coeffmins[i],v)
        adjusted = (a-l,b-52*l+42*m,c-136*l+182*m)
        rec = (D,j,k,m,adjusted)
        records.append(rec)
        if D < 0:
            negative.append(rec)
        if D < small_only(a,b,c,L):
            improved.append(j)
        typ = ("none" if l==0 else "full" if l==L else "partial",
               "none" if m==0 else "all" if m==M else "some")
        types[typ] = types.get(typ,0)+1
    print("q",q,"prime count",len(records),"last j",records[-1][1])
    print("min (D,j,k,m,gamma)",min(records),"negative count",len(negative))
    if negative:
        print("first negative",negative[0])
    print("exact coefficient minima",coeffmins,"optimizer types",types)
    print("strict improvement over small only:",len(improved),
          "first/last", (improved[0],improved[-1]) if improved else None,
          "D minima strictly increasing in j:",
          all(v[0]>u[0] for u,v in zip(records,records[1:])))
```
