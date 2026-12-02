```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
import numpy as np

R = tuple(tuple(((a << j) | (a >> (7-j))) & 127 for j in range(7))
          for a in range(128))
reps = [a for a in range(1,127) if a == min(R[a])]

# Direct, full-rank binary certificates for the t=0 case (no dualization).
def basis_certificate(a):
    I = [i for i in range(7) if a >> i & 1]
    J = [i for i in range(7) if not (a >> i & 1)]
    c = [0]*7
    for j,i in enumerate(I):
        c[i] = 1 << j
    for v in product(range(1,1 << len(I)), repeat=len(J)):
        for i,z in zip(J,v):
            c[i] = z
        if all(all(any((w & c[(i+h)%7]).bit_count() % 2 for i in I)
                   for w in range(1,1 << len(I))) for h in range(7)):
            return tuple(c)
    raise AssertionError(a)

print("primary binary column certificates", [(a,basis_certificate(a)) for a in reps],
      flush=True)

def unions(v):
    u = [0]
    for x in v:
        u += [x|z for z in u]
    return u

E,Q = {},{}
for a in reps:
    u = unions(R[a])
    E[a] = [(x & ~a).bit_count() for x in u]
    Q[a] = [(a & ~x).bit_count() for x in R[u[11]]]

@lru_cache(None)
def secondary(t,D):
    return prod(1-F(1,1 << max(t,x-t)) for x in D)

def caps(aa):
    r = len(aa)
    e = list(map(sum,zip(*(E[a] for a in aa))))
    q = list(map(sum,zip(*(Q[a] for a in aa))))
    M0 = sum(1 << h for h in range(7) if q[h])
    if not M0:
        return {}
    f = [(-1)**j.bit_count() << (7*r-v) for j,v in enumerate(e)]
    for i in range(7):
        for j in range(128):
            if j >> i & 1:
                f[j] += f[j ^ (1 << i)]
    M, bound = M0, F(0)
    while M:
        bad = [i for i in range(7) if M >> i & 1]
        numerator = sum(1-F(1,1 << q[h]) for h in bad)
        missed = max(f[127 ^ sum(1 << ((h-i)%7) for i in bad)] for h in bad)
        bound = max(bound,numerator*(1 << (7*r))/missed)
        M = (M-1) & M0
    dist = tuple(e[1 << j] for j in range(7))
    assert max(dist) <= 12
    ans = {}
    for t in range(1,9):
        z = bound/secondary(t,dist)
        if z > 1 << max(e[11],t):
            ans[t] = ((z.numerator-1)//z.denominator).bit_length()-1
    assert all(t < 7 for t in ans)
    return ans

def configurations(aa):
    I = tuple(range(len(aa)))
    for k in range(len(aa)+1):
        for left in combinations(I,k):
            for right in permutations(I,k):
                l = [aa[i] for i in I if i not in left]
                r = [aa[i] for i in I if i not in right]
                for ends in product((0,127),repeat=len(l)):
                    for starts in set(permutations(ends)):
                        free = list(zip(l,ends)) + list(zip(starts,r))
                        for shifts in product(range(7),repeat=k):
                            yield tuple(sorted(free + [(aa[i],R[aa[j]][h])
                                    for i,j,h in zip(left,right,shifts)]))

@lru_cache(None)
def local_witnesses(a,b,x):
    return sum(1 << j for j,v in enumerate(R[a]+R[b]) if not v & ~x)

@lru_cache(None)
def row_distribution(a,b):
    return tuple(Counter(local_witnesses(a,b,x) for x in range(128)).items())

@lru_cache(None)
def flags(p):
    y = np.arange(16384,dtype=np.int32)
    orbit = np.zeros(16384,dtype=bool)
    compatible = (y & 1) != 0
    for h in range(7):
        k = R[11][h] | (128 << h)
        ph = R[p&127][h] | (R[p>>7][h] << 7)
        orbit |= (y & k) == k
        compatible &= (y & ph) != 0
    return (orbit.astype(np.uint8) | (compatible.astype(np.uint8) << 1)).tobytes()

def count(rows, cap=None):
    t = min(sum((R[b][h] & ~a).bit_count() for a,b in rows) for h in range(7))
    if cap is not None and t not in cap:
        return
    p,d = 16383,0
    for a,b in rows:
        A = a | R[a][1] | R[a][3] | b
        p &= local_witnesses(a,b,A)
        d += (A & ~a).bit_count()
    if cap is not None and (d > cap[t] or (p&127) == 127):
        return

    # Independent of the Mobius count: enumerate all physical subsets of
    # each seven-point row, combining rows by intersection of witness masks.
    flag = flags(p)
    dp = {16383:1}
    for hist in sorted((row_distribution(a,b) for a,b in rows),key=len):
        nxt = Counter()
        for u,nu in dp.items():
            for v,nv in hist:
                z = u & v
                if flag[z]:
                    nxt[z] += nu*nv
        dp = nxt
    N = sum(dp.values())
    T = 1 << sum(7-a.bit_count() for a,b in rows)
    orbit = sum(v for u,v in dp.items() if flag[u] & 1)
    gain = sum(v for u,v in dp.items() if not (u & 1))
    return N,T,orbit,N-orbit,gain,T+gain-N

for r in range(1,5):
    signs = Counter()
    best = None
    profiles = 0
    for aa in combinations_with_replacement(reps,r):
        cap = caps(aa)
        if not cap:
            continue
        profiles += 1
        for rows in set(configurations(aa)):
            result = count(rows,cap)
            if result is None:
                continue
            N,T = result[:2]
            signs[(N>T)-(N<T)] += 1
            if best is None or F(N,T) > best[0]:
                best = (F(N,T),rows,result)
    print("r, surviving profiles, direct-count signs, best:",r,profiles,dict(signs),best,
          flush=True)

for label,rows in [
    ("m=1,s=0,B={1,2,3,5}",((46,46),)),
    ("m=2,s=1,B={0}",((1,0),(0,1))),
    ("m=3,s=1,B=H union {2}",((127,2),(0,127),(1,0))),
]:
    print(label,"(N,star,orbit,added,gain,loss)",count(rows),flush=True)
```
