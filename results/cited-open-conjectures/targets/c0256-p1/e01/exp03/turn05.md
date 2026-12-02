```python
from collections import Counter
from time import monotonic

start = monotonic()
m, N = 512, 1024
M, F = (1 << m) - 1, (1 << N) - 1
B = [1 << i for i in range(m)]

def ix(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b

def rot(v, k, n=m, mask=M):
    k %= n
    return ((v << k) & mask) | (v >> (n-k))

def profile(w):
    O = sum(B[i] for i, c in enumerate(w) if c == "1")
    D, P = [0]*m, [0]*m
    for a in range(m//2+1):
        S = O & rot(O, -a)
        d = p = 0
        for i in ix(S):
            d |= rot(S, -i)
            p |= rot(S, i+1)
            if d == p == M:
                break
        D[a] = D[-a % m] = d
        P[a] = p
        P[-a % m] = rot(p, 2*a)
    return O, D, P

def cover(V, G, reverse):
    k = 0
    while V:
        k += 1
        C = V
        while C:
            b = B[C.bit_length()-1] if reverse else C & -C
            V ^= b
            C &= V & G[b.bit_length()-1]
    return k

def bound(data, t):
    O0, D, P = data
    O = sum(1 << (2*i+1) for i in ix(rot(O0,t)))
    neg = sum(1 << (-x % N) for x in ix(O))
    Q = [rot(O,-k,N,F) & rot(O,k,N,F) for k in range(N)]
    R = [rot(O,-k,N,F) & rot(neg,k,N,F) for k in range(N)]
    def link(a,u):
        w = Q[(a-u) % N] & R[a+u]
        return (w | (w >> m)) & M

    W = [D[a] | rot(P[a],2*t) for a in range(m)]
    H = W[:]
    for a in range(m):
        for u in ix(M ^ W[a]):
            if W[u] & B[a]:
                H[a] |= B[u]

    G0 = [0]*m
    banned = 1
    for a in range(1,m):
        row = link(a,a)
        if row & B[a]:
            banned |= B[a]
        G0[a] |= row
        for v in ix(row):
            G0[v] |= B[a]
        if H[a] & B[a]:
            v = (2*a) % m
            G0[a] |= B[v]
            G0[v] |= B[a]

    cache = {}
    def anchor_cap(a, V, incumbent):
        L = V & ~(B[a] | G0[a])
        T = rot(V,-a)
        # E and E-a lie in V union (V-a); their intersection must
        # avoid H[a] and lie in V intersect (V-a).
        cap = min(1 + L.bit_count(),
                  ((V | T).bit_count() + (V & T & ~H[a]).bit_count())//2)
        if cap <= incumbent:
            return cap
        if a not in cache:
            G = G0[:]
            for u in ix(L):
                G[u] |= link(a,u)
                if H[a] & B[u]:
                    v = (a+u) % m
                    G[u] |= B[v]
                    G[v] |= B[u]
                v = (a-u) % m
                if H[u] & B[v]:
                    G[u] |= B[v]
                    G[v] |= B[u]
            cache[a] = G
        G = cache[a]
        cap = min(cap, 1 + cover(L,G,False))
        if cap > incumbent:
            cap = min(cap, 1 + cover(L,G,True))
        return cap

    V = M ^ banned
    upper = 128  # certified lower witness: all original evens 4 mod 8
    order = sorted(ix(V), key=lambda a: (not (a&1), (V & ~G0[a]).bit_count()))
    for _ in range(4):
        pending = []
        for a in order:
            if V.bit_count() <= upper:
                return upper
            u = anchor_cap(a,V,upper)
            if u <= upper:
                V ^= B[a]
                cache.pop(a,None)
            else:
                pending.append((u,a))
        old = len(order)
        order = [a for _,a in sorted(pending)]
        if len(order) == old:
            break

    # Charge each remaining completion to its first selected anchor.
    # This still certifies a numerical upper bound if peeling stalled.
    for a in order:
        if V.bit_count() <= upper:
            break
        upper = max(upper,anchor_cap(a,V,upper))
        V ^= B[a]
        cache.pop(a,None)
    return upper

jobs = []
for s in range(321,342):
    for p in range(2*s-m,s//2+1):
        q, r = s-2*p, m-2*s+p
        A, X, Z = "110"*p, "10"*q, "0"*r
        for order, w in enumerate(dict.fromkeys((A+X+Z,A+Z+X))):
            jobs.append(((s,p,q,r,order),w))
assert len(jobs) == 651
# Spread a time-limited sweep over all the odd counts, rather than
# exhausting only one end of the range.
import random
random.Random(1024).shuffle(jobs)
hist = Counter()
worst = (-1,None)
for par,w in jobs:
    if monotonic()-start > 185:
        break
    u = bound(profile(w),0)
    hist[u] += 1
    if par[0]+u > worst[0]:
        worst = (par[0]+u,(par,u))
print("run words, t=0: completed",sum(hist.values()),"of 651",
      "even upper bound:frequency",sorted(hist.items()),
      "largest total bound and parameters",worst,flush=True)

# The three words attaining the previous worst total bound of 615.
extreme = [("110"*169+"10"+"0"*3), ("110"*169+"0"*3+"10"),
           ("110"*170+"10")]
data = [profile(w) for w in extreme]
stats = [Counter() for _ in extreme]
for t in range(256):
    if monotonic()-start > 273:
        break
    for j,d in enumerate(data):
        stats[j][bound(d,t)] += 1
for j,h in enumerate(stats):
    print("extreme word",j,"rotations covered",2*sum(h.values()),
          "even upper bound:representative count",sorted(h.items()),flush=True)
```
