```python
from itertools import combinations
from functools import reduce
from math import gcd, prod, isqrt
from operator import xor
from collections import Counter

F = (0,6,15,21,22,23)
target = (0,1,6,8,11,19,23)  # first unresolved seven in G-J/X Table 1
holes = [(0,1,2,4,10,15,22), (0,1,2,4,10,17,22),
         (0,1,2,4,10,21,22), (0,1,2,4,11,15,22)]
primes = [p for p in range(2,128) if all(p % j for j in range(2,isqrt(p)+1))]

def canon(S):
    S = sorted(S)
    g = gcd(*(i-S[0] for i in S))
    T = tuple((i-S[0])//g for i in S)
    return min(T,tuple(T[-1]-i for i in reversed(T)))

def model(S):
    # X=A/(x+c), Y=B*y/(x+c)^3 gives a monic split quintic;
    # the sextic infinities map to (0,+-B).
    opts = []
    for c in S:
        ds = [i-c for i in S if i != c]
        K = prod(ds)
        A = 1 if K > 0 else -1
        for p in primes:
            vv = []
            for d in ds:
                d = abs(d)
                n = 0
                while d % p == 0:
                    d //= p
                    n += 1
                vv.append(n)
            m = max(vv)
            A *= p**(m+((sum(vv)-m)%2))
        E = tuple(sorted(-A//d for d in ds))
        B = isqrt(A**5//K)
        assert B*B*K == A**5 and B*B == prod(-e for e in E)
        opts.append((max(map(abs,E)),abs(B),c,A,E,B))
    return min(opts)[2:]

def insert(B,v):
    while v:
        i = v.bit_length()-1
        if i not in B:
            B[i] = v
            return
        v ^= B[i]

def signature(E):
    return [tuple(ri-rj if i != j else prod(ri-r for r in E if r != ri)
                  for j,rj in enumerate(E)) for i,ri in enumerate(E)]

qr = {p:{i*i%p for i in range(1,p)} for p in primes}
def local_class(z,p):
    assert z
    k = 0
    while z % p == 0:
        k ^= 1
        z //= p
    if p == 2:
        return 4*k + 2*int(z%8 in (3,5)) + int(z%4 == 3)
    return 2*k + int(z%p not in qr[p])

def local_data(E,p,torsion):
    width,goal = (3,6) if p == 2 else (2,4)
    lim = 1 << width
    B = {}
    def pack(v):
        return sum(t << (width*i) for i,t in enumerate(v))
    def record(v):
        assert reduce(xor,v) == 0
        insert(B,pack(v))
    def cl(z):
        return local_class(z,p)
    for t in torsion+[tuple(-e for e in E)]:
        record([cl(z) for z in t])

    def try_x(num,den=1):
        a = [num-e*den for e in E]
        if all(a):
            k = cl(den)
            v = [cl(z)^k for z in a]
            if not reduce(xor,v):
                record(v)

    if p == 2:
        for den in (2,4):
            for num in (1,3,5,7):
                try_x(num,den)
    for e in E:
        if len(B) == goal:
            break
        depth = 0
        for f in E:
            if f == e:
                continue
            z,k = f-e,0
            while z%p == 0:
                z //= p
                k += 1
            depth = max(depth,k)
        for k in range(depth+4):
            for u in ((1,3,5,7) if p == 2 else range(1,p)):
                try_x(e+p**k*u)
            if len(B) == goal:
                break

    if len(B) < goal:
        # Degree-two divisors over an unramified quadratic extension.
        # For odd p the norm detects a square unit; at 2 explicitly
        # test whether f(Z) is a square modulo 8, enough by Hensel.
        for b in (range(1,8,2) if p == 2 else range(p)):
            for c in (range(1,8,2) if p == 2 else range(p)):
                if p != 2 and ((b*b-4*c)%p in qr[p] or (b*b-4*c)%p == 0):
                    continue
                v = [cl(e*e+b*e+c) for e in E]
                if reduce(xor,v):
                    continue
                if p == 2:
                    a0,a1 = 1,0
                    for e in E:
                        a0,a1 = (-e*a0-c*a1)%8,(a0-(e+b)*a1)%8
                    if not any((i*i-c*j*j)%8 == a0 and (2*i*j-b*j*j)%8 == a1
                               for i in range(8) for j in range(8)):
                        continue
                record(v)
                if len(B) == goal:
                    break
            if len(B) == goal:
                break

    def dual(v):
        h = 0
        for i in range(5):
            x = (v>>(width*i))%lim
            if p == 2:
                d = (x&1) | ((x&2)<<1) | ((x&4)>>1)
            else:
                u,n = x&1,x>>1
                d = n | ((u ^ (n*int(p%4 == 3)))<<1)
            h |= d<<(width*i)
        return h
    assert len(B) <= goal
    H = [dual(v) for v in B.values()]
    assert all(not ((h&v).bit_count()%2) for h in H for v in B.values())
    return width,goal,B,H

def rank_bound(S,detail=False):
    c,A,E,B0 = model(S)
    torsion = signature(E)
    # Global squareclasses in the split 2-descent: a valuation at p
    # can occur only in components whose roots collide modulo p.
    # The xor of valuations is zero. At R the two possible sign
    # generators come from the three real intervals with f >= 0.
    cols = [(1,-1,-1,-1,-1),(1,1,1,-1,-1)]
    bad = {2}
    for p in primes:
        ix = [i for i in range(5) if any(i != j and (E[i]-E[j])%p == 0
                                           for j in range(5))]
        if ix:
            bad.add(p)
            for i in ix[1:]:
                cols.append(tuple(p if k in (ix[0],i) else 1 for k in range(5)))
    full_eq,all_eq = {},{}
    log = []
    for p in sorted(bad):
        w,goal,L,H = local_data(E,p,torsion)
        loc = [sum(local_class(v,p)<<(w*i) for i,v in enumerate(col)) for col in cols]
        if len(L) == goal:
            # Here the actual local image is known in full by cardinality.
            # Impose membership directly, without using a pairing formula.
            remainders = loc[:]
            for pivot in sorted(L,reverse=True):
                remainders = [v ^ L[pivot] if (v>>pivot)&1 else v for v in remainders]
            for k in range(5*w):
                eq = sum(((v>>k)&1)<<i for i,v in enumerate(remainders))
                insert(full_eq,eq)
                insert(all_eq,eq)
        else:
            # The local Kummer image is isotropic for the sum of the
            # coordinate Hilbert symbols. A partial image still supplies
            # necessary equations, but is NEVER used as the full image.
            for h in H:
                insert(all_eq,sum((((h&v).bit_count()%2)<<i) for i,v in enumerate(loc)))
        log.append((p,len(L),goal,len(full_eq),len(all_eq)))
    u0 = len(cols)-len(full_eq)-4
    u1 = len(cols)-len(all_eq)-4
    assert 0 <= u1 <= u0
    if detail:
        print("descent: S,c,A,roots,B,global dimension,local ranks,upper bounds:",
              S,c,A,E,B0,len(cols),log,(u0,u1))
    return u0,u1

def no_translate_primes(S):
    return [p for p in primes if p > 2 and len({i%p for i in S}) == 6 and
            not any(all((t+i)%p in R for i in S)
                    for R in (qr[p]|{0},set(range(p))-qr[p]) for t in range(p))]

# Test the published open seven, its one-index neighbours, and the four
# uncovered examples from turn 1. Reuse identical sextic curves.
sevens = set(holes+[target])
for old in target:
    for new in range(35):
        if new not in target:
            v = sorted((set(target)-{old})|{new})
            sevens.add(tuple(x-v[0] for x in v))
anchors = {P:{canon(J) for J in combinations(P,6)} for P in sevens}
shapes = sorted(set.union(*anchors.values()) | {canon(F)})
cal = rank_bound(canon(F),True)
print("calibration rank bounds, F:",cal)
cache = {S:rank_bound(S) for S in shapes}
print("normalized sevens, inequivalent sextets:",len(sevens),len(shapes))
print("rank-upper-bound histogram (full-local-images only, also partial isotropy):",
      sorted(Counter(cache.values()).items()))
qualified = {S:no_translate_primes(S) for S in shapes if cache[S][1] <= 1}
qualified = {S:ps for S,ps in qualified.items() if ps}
print("rank <= 1 plus a no-translate good prime, before disk test:",len(qualified))
print("sevens reached BEFORE disk test (not exclusions):",
      sum(any(S in qualified for S in v) for v in anchors.values()))
def priority(S):
    return (S not in anchors[target],cache[S][0]>1,
            -sum(S in v for v in anchors.values()),qualified[S][0],S)
for S in sorted(qualified,key=priority)[:30]:
    print("disk candidate",S,"rank bounds",cache[S],"primes",qualified[S][:6],
          "sevens reached",sum(S in v for v in anchors.values()))
for P in [target]+holes:
    print("target-specific",P,[(S,cache[S],qualified.get(S,[])[:2]) for S in sorted(anchors[P])])
```
