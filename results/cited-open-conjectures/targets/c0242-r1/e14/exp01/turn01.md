```python
from math import comb
from itertools import product
from collections import defaultdict
import numpy as np
from sympy import primerange, isprime

U = np.uint64
LANES = sum(1 << (16*j) for j in range(4))
GUARD = U(32768 * LANES)

def pack(v):
    assert all(0 <= int(x) < 16384 for x in v)
    return U(sum(int(x) << (16*j) for j, x in enumerate(v)))

def addmod(x, y, p):
    z = x + y
    flags = ((z + U((32768-p)*LANES)) & GUARD) >> U(15)
    return z - flags * U(p)

def sums(columns, p):
    a = np.empty(1 << len(columns), dtype=U)
    a[0] = 0
    for j, c in enumerate(columns):
        d = 1 << j
        a[d:2*d] = addmod(a[:d], c, p)
    return a

def decode(indices, mask):
    result = []
    while mask:
        bit = mask & -mask
        result.append(indices[bit.bit_length()-1])
        mask ^= bit
    return tuple(result)

def representatives(n):
    m = n-3
    parent = list(range(n+1))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for d, p in ((4, 2069), (2, 4139)):
        if d*p > n:
            continue
        assert d*p >= m and isprime(p)
        w = [(-1)**j * comb(d,j) for j in range(d+1)]
        allowed = [x for x in product((0,1), repeat=d+1)
                   if sum(a*b for a,b in zip(w,x)) % p == 0]
        assert allowed == [(0,)*(d+1), (1,)*(d+1)]
        for s in range(n-d*p+1):
            for j in range(1,d+1):
                a, b = root(s), root(s+j*p)
                parent[max(a,b)] = min(a,b)
    return [root(i) for i in range(n+1)]

def positions(n, p):
    a, r = divmod(n-3, p)
    assert r+3 < p
    for b in range(a+1):
        yield from range(b*p, b*p+r+4)

def columns(n, p, rep, exact):
    # Read coefficients directly from the signed integer binomial row.
    # The four entries at k multiply F(k) in W_0,...,W_3.
    a, r = divmod(n-3, p)
    c = {}
    for k in positions(n,p):
        v = c.setdefault(rep[k], [0]*4)
        for s in range(4):
            i = k-s
            if 0 <= i <= n-3:
                v[s] = (v[s] + exact[i]) % p
    # Independently verify the omitted coefficients are all zero.
    assert all(exact[i] % p == 0 for i in range(n-2) if i % p > r)
    return c

def advance(n, p, rep, exact, known, parents):
    c = columns(n,p,rep,exact)
    free = sorted(c.keys() - known)
    groups = defaultdict(list)
    for bits in parents:
        v = [0]*4
        for k in bits:
            if k in c:
                for s in range(4):
                    v[s] += c[k][s]
        groups[pack([(-x) % p for x in v])].append(bits)
    if p == 4111:
        assert len(free) == 32
        cut = 16
    else:
        cut = min(len(free), 22, (len(free)+(len(groups)-1).bit_length()+1)//2)
    left, right = free[:cut], free[cut:]
    L = sums([pack(c[k]) for k in left], p)
    perm = np.argsort(L)
    L = L[perm]
    R = sums([pack([(-x)%p for x in c[k]]) for k in right], p)
    out = []
    for target, sources in groups.items():
        wanted = addmod(R,target,p)
        lo = L.searchsorted(wanted)
        hits = np.flatnonzero((lo < len(L)) & (L[np.minimum(lo,len(L)-1)] == wanted))
        hi = L.searchsorted(wanted[hits], side="right")
        for j, stop in zip(hits,hi):
            rb = decode(right,int(j))
            for idx in perm[lo[j]:stop]:
                ext = rb + decode(left,int(idx))
                out.extend(src + ext for src in sources)
    known.update(c)
    assert any(not bits for bits in out)
    return out, len(free)

def schedule(n, rep, known):
    known = known.copy()
    queues = [
        [p for p in primerange(3121,8147) if (n-3)//p == a
         and (n-3)%p+3 < p and (a == 1 or p < 4111)]
        for a in (1,2)
    ]
    steps = []
    while queues[1]:
        opts = []
        for q in queues:
            if q:
                p = q[-1]
                extra = {rep[k] for k in positions(n,p)} - known
                opts.append((len(extra),-p,extra,q))
        width, negp, extra, q = min(opts, key=lambda x:x[:2])
        q.pop()
        known.update(extra)
        steps.append((-negp,width))
    return steps

for n in range(8276,8280):
    m = n-3
    exact = [1]
    for i in range(m):
        exact.append(-exact[-1]*(m-i)//(i+1))
    rep = representatives(n)
    parents, known = [()], {rep[0]}
    primes = list(reversed(list(primerange(8147,m+1)))) + [4133,4129,4127,4111]
    for p in primes:
        parents, width = advance(n,p,rep,exact,known,parents)
        print("join",n,p,"new_bits",width,"survivors",len(parents),flush=True)
    print("seed",n,"known_classes",len(known),"zero_parents",parents.count(()),
          "nonzero_representative_sets",
          [sorted(b) for b in parents if b][:20],flush=True)
    plan = schedule(n,rep,known)
    print("continuation",n,"steps",len(plan),"width_above_32",
          [(p,w) for p,w in plan if w>32],flush=True)
```
