```python
from collections import Counter
from functools import lru_cache
from itertools import groupby
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

n, D = 8217, 8214
free = set(range(225, 4001)) - set(range(1369,1373)) - set(range(2731,2758))
primes = list(reversed(list(primerange(4110, n-224))))
CAP = 22
tic = monotonic()

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def intervals(s):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(sorted(s)),lambda z:z[1]-z[0])
            for v in [[k for _,k in g]]]

@lru_cache(None)
def rows(p):
    d = D-p
    b = np.zeros(d+7, dtype=np.int32)
    b[3] = 1
    for i in range(1,d+1):
        b[i+3] = -int(b[i+2])*(d-i+1)*pow(i,-1,p) % p
    r = n-p
    C = np.stack([b[3-t:3-t+r+1] for t in range(4)], axis=1)
    for k in (0,r//2,r):
        for t in range(4):
            h = k-t
            assert C[k,t] == ((-1)**h*comb(D,h) % p if h >= 0 else 0)
    return C

one = 0x0001000100010001
guard = np.uint64(one << 14)
def pack(c):
    return np.uint64(sum(int(v) << (16*j) for j,v in enumerate(c)))
def add(x,y,P):
    z = x+y
    f = (z+(guard-P)) & guard
    return z-((f-(f >> np.uint64(14))) & P)
def sums(cols,P):
    a = np.empty(1 << len(cols), dtype=np.uint64)
    a[0] = 0
    for j,c in enumerate(cols):
        h = 1 << j
        a[h:2*h] = add(a[:h],c,P)
    return a
def scatter(x,I):
    return sum(1 << I[i] for i in positions(x))

# A state is a pair of support masks, indexed by distance from either end.
# Reflection exchanges the masks; it does not force them to be equal.
def join(p,I,states):
    m = len(I)
    if m > CAP or (len(states) << m) > 16000000:
        return None
    C = rows(p)
    P = np.uint64(p*one)
    A = sums([pack(C[k]) for k in I],P)
    perm = A.argsort(kind="stable")
    keys = A[perm]
    del A
    h = min(m,17)
    neg = [pack((-C[k,::-1]) % p) for k in I]
    low, high = sums(neg[:h],P), sums(neg[h:],P)
    children = set()
    for L,R in states:
        base = np.zeros(4,dtype=np.int32)
        for k in positions(L):
            base += C[k]
        for k in positions(R):
            base += C[k,::-1]
        off = pack((-base) % p)
        for i,v in enumerate(high):
            target = add(low,add(v,off,P),P)
            order = target.argsort(kind="stable")
            vals = target[order]
            a = keys.searchsorted(vals)
            hit = np.flatnonzero(keys[np.minimum(a,len(keys)-1)] == vals)
            if not len(hit):
                continue
            b = keys.searchsorted(vals[hit],side="right")
            if int((b-a[hit]).sum()) > 8192:
                return None
            for z,e in zip(hit,b):
                rr = R | scatter((i<<h) | int(order[z]),I)
                for l in perm[a[z]:e]:
                    ll = L | scatter(int(l),I)
                    if ll or rr:
                        children.add((max(ll,rr),min(ll,rr)))
            if len(children) > 8192:
                return None
    return children

def firsts(states):
    return {((x|y) & -(x|y)).bit_length()-1 for x,y in states}

pending = set()
reasons, killed, joins = Counter(), Counter(), Counter()
complete_checked = 0
witness = None
prev = 224
for j,p in enumerate(primes):
    r = n-p
    I = sorted(k for k in range(prev+1,min(r,4000)+1) if k in free)
    prev = r
    if not I:
        continue
    if monotonic()-tic > 235:
        pending.update(I)
        reasons["time"] += len(I)
        continue
    if len(I) > CAP:
        pending.update(I[:-CAP])
        reasons["wide first strip"] += len(I)-CAP
        I = I[-CAP:]
    active = set(I)
    states = {(0,0)}
    oldr = I[0]-1
    for step,q in enumerate(primes[j:],1):
        rq = n-q
        new = sorted(k for k in range(oldr+1,min(rq,4000)+1) if k in free)
        children = join(q,new,states)
        joins[step] += 1
        if children is None:
            pending.update(active)
            reasons["join budget at step "+str(step)] += len(active)
            break
        remain = firsts(children)
        assert remain <= active
        killed[step] += len(active-remain)
        states,active,oldr = children,remain,rq
        if not states:
            break
        if rq >= 4000:
            for L,R in states:
                S = sorted([*positions(L), *(n-k for k in positions(R))])
                w = [(-1)**k*comb(n,k) for k in S]
                M = tuple(sum(b*k**a for k,b in zip(S,w)) for a in range(4))
                complete_checked += 1
                if M == (0,0,0,0):
                    witness = (S,M)
                    break
            if witness is None:
                killed["integer"] += len(active)
            break
        if monotonic()-tic > 235:
            pending.update(active)
            reasons["time"] += len(active)
            break
    if witness is not None:
        break
    if j % 80 == 0:
        print("through first strip",r,"unresolved so far",len(pending),
              "seconds",round(monotonic()-tic,1),flush=True)

print("candidate:",witness,"complete nonconstant supports checked:",complete_checked)
print("first-deviation indices:",len(free),"eliminated by step:",dict(killed))
print("join attempts:",dict(joins),"unresolved reasons:",dict(reasons))
print("unresolved first-deviation intervals:",intervals(pending))
if witness is None:
    assert sum(killed.values()) + len(pending) == len(free)
```
