```python
from itertools import combinations
from functools import lru_cache
from math import gcd, comb
from random import Random
from time import monotonic

rng = Random(710932)
start = monotonic()
deadline = start + 255

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, j, n):
    return ((x << j) | (x >> (n-j))) & ((1 << n)-1)

def shapes(n):
    for r in (1, 2, 3):
        for ends in combinations(range(1, n), 2*r-1):
            e = (0,) + ends + (n,)
            s = tuple(b-a for a,b in zip(e,e[1:]))
            if not 3 <= sum(s[::2]) <= n-4:
                continue
            if any(s[2*i:]+s[:2*i] < s for i in range(1,r)):
                continue
            yield sum(((1 << s[2*i])-1) << e[2*i] for i in range(r))

def rank(vs):
    piv = {}
    for x in vs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

@lru_cache(None)
def tables(d):
    width = 1 << d
    allv = (1 << width)-1
    low = tuple(allv // ((1 << (1 << j))+1) for j in range(d))
    @lru_cache(None)
    def coordinate_span(m):
        if not m:
            return 1
        b = m & -m
        v = coordinate_span(m ^ b)
        return v | (v << b)
    return width, allv, low, coordinate_span

def translated_span(v, x, low):
    for i in bits(x):
        k = 1 << i
        v = ((v & low[i]) << k) | ((v >> k) & low[i])
    return v

def dual(n, cols, Q):
    # The Q-columns are the identity. Construct columns of a parity-check matrix.
    base = list(bits(Q))
    rest = list(bits(((1 << n)-1) ^ Q))
    out = [0]*n
    for j,i in enumerate(rest):
        out[i] = 1 << j
        for k in bits(cols[i]):
            out[base[k]] |= 1 << j
    return out

def all_bases(n, D, cols):
    d = D.bit_count()
    return all(0 <= v < (1 << d) for v in cols) and all(
        rank(cols[i] for i in bits(rot(D,t,n))) == d for t in range(n))

def clique_certificate(n, D, tries=60):
    # Color S by XOR of columns at deleted coordinates. If two sets have
    # a shared witness t, their deletions lie in D+t; independence there
    # gives different colors for distinct sets. Thus every mask clique
    # weighs <= 2^|D|. A one-label star attains this for any nonempty T.
    full = (1 << n)-1
    Q = D if 2*D.bit_count() <= n else full ^ D
    d = Q.bit_count()
    width, allv, low, coordinate_span = tables(d)
    base = list(bits(Q))
    rest = list(bits(full ^ Q))
    shifts = sorted({rot(Q,t,n) for t in range(n)})
    inc = [[i for i,q in enumerate(shifts) if q >> j & 1] for j in range(n)]
    initial = [coordinate_span(sum(1 << j for j,p in enumerate(base) if q >> p & 1))
               for q in shifts]
    for trial in range(1, tries+1):
        spans = initial.copy()
        cols = [0]*n
        for j,i in enumerate(base):
            cols[i] = 1 << j
        rng.shuffle(rest)
        for p in rest:
            bad = 0
            for i in inc[p]:
                bad |= spans[i]
            valid = allv ^ bad
            if not valid:
                break
            u = rng.randrange(width)
            after = valid >> u
            x = u+(after & -after).bit_length()-1 if after else (valid & -valid).bit_length()-1
            cols[p] = x
            for i in inc[p]:
                spans[i] |= translated_span(spans[i], x, low)
        else:
            assert all_bases(n,Q,cols)
            other = dual(n,cols,Q)
            assert all_bases(n,full ^ Q,other)
            return (cols if Q == D else other), trial
    return None, tries

def orbit_in(n, D, pool):
    full = (1 << n)-1
    hit = set()
    for u in range(1,n):
        if gcd(n,u) != 1:
            continue
        y = sum(1 << ((u*i)%n) for i in bits(D))
        for t in range(n):
            z = rot(y,t,n)
            if z in pool:
                hit.add(z)
            if full ^ z in pool:
                hit.add(full ^ z)
    return hit

def mobius_check(n, D, T, cols):
    A = [(1 << n)-1]
    for t in T:
        A += [v & rot(D,t,n) for v in A]
    w = [1 << a.bit_count() for a in A]
    for j in range(len(T)):
        for m in range(1 << len(T)):
            if not m & (1 << j):
                w[m] -= w[m | (1 << j)]
    star = sum(w[m] for m in range(1,len(w),2))
    assert min(w) >= 0 and sum(w) == 1 << n and star == 1 << D.bit_count()
    # Independently confirm the matching lower/upper certificates on this T.
    assert all(rank(cols[i] for i in bits(rot(D,t,n))) == D.bit_count() for t in T)
    return star, sum(v > 0 for v in w[1:])

n, D = 7, 11
cert, _ = clique_certificate(n,D)
print("seed D",D,"binary columns",cert,"(clique optimum,positive masks)",
      mobius_check(n,D,tuple(range(7)),cert),flush=True)

for n in range(7,31):
    ds = list(shapes(n))
    todo = set(ds)
    assert len(todo) == len(ds)
    solved = classes = hardest = 0
    failed = []
    example = None
    for D in ds:
        if monotonic() > deadline:
            break
        if D not in todo:
            continue
        orbit = orbit_in(n,D,todo)
        todo -= orbit
        classes += 1
        cert, attempts = clique_certificate(n,D)
        if cert is None:
            failed.append((D,len(orbit)))
            continue
        solved += len(orbit)
        if attempts > hardest:
            hardest = attempts
            example = (D,cert)
    k = min(n,9)
    print("n",n,"cyclic D reps",len(ds),"signed affine classes processed",classes,
          "certified D reps",solved,"unresolved classes (D,orbit size)",failed[:8],
          "total unresolved processed",sum(c for _,c in failed),"unprocessed",len(todo),
          "certified D,T pairs at k="+str(k),solved*comb(n,k),
          "maximum successful attempts",hardest,"sec",round(monotonic()-start,1),flush=True)
    if n in (14,21,28) and example:
        D,cert = example
        T = tuple(sorted(rng.sample(range(n),9)))
        print("example n,D,T,columns,(optimum,positive masks)",
              n,D,T,cert,mobius_check(n,D,T,cert),flush=True)
    if monotonic() > deadline:
        break
```
