```python
from functools import lru_cache
from itertools import combinations
from math import prod
from sympy import factorint

# Independent dual check of the descent. On the split odd-degree model
# the local Tate pairing on norm-square tuples is the product of the
# five Hilbert symbols. Every global Kummer class pairs trivially with
# each local point class, including the branch-point classes.
S = (0, 1, 12, 22, 51, 53)
L = prod(S[1:])
E = tuple(-L//s for s in S[1:])
bad = sorted({2} | {int(p) for x,y in combinations(E,2)
                     for p in factorint(abs(x-y))})
G = [-1] + bad
nc = 4*len(G)

@lru_cache(None)
def vu(n,p):
    assert n
    v = 0
    while n%p == 0:
        n //= p
        v += 1
    return v,n

def hil(a,b,p):
    if p == 0:
        return int(a < 0 and b < 0)
    k,u = vu(a,p)
    l,v = vu(b,p)
    if p == 2:
        return (((u-1)//2)*((v-1)//2) + k*((v*v-1)//8)
                + l*((u*u-1)//8)) % 2
    return (k*l*((p-1)//2)
            + l*int(pow(u%p,(p-1)//2,p) != 1)
            + k*int(pow(v%p,(p-1)//2,p) != 1)) % 2

def square_at(n,p):
    if p == 0:
        return n > 0
    v,u = vu(n,p)
    return not v%2 and (u%8 == 1 if p==2 else pow(u%p,(p-1)//2,p)==1)

def at(x):
    return tuple(x-r for r in E)

probes = []
for i,e in enumerate(E):
    w = list(at(e))
    w[i] = prod(z for z in w if z)
    probes.append(tuple(w))
probes.append(at(0))  # D
extra = {2:E[0]+3, 13:E[0]-1, 17:E[0]+3, 31:E[0]+6}

def independent(r,b):
    while r:
        j = r.bit_length()-1
        if j not in b:
            b[j] = r
            return True
        r ^= b[j]
    return False

def global_bits(n):
    w = int(n<0)
    n = abs(n)
    for j,p in enumerate(bad,1):
        v,n = vu(n,p)
        w |= (v%2)<<j
    assert n==1
    return w

known = []
for w in probes[:4]+probes[5:]:
    ss = [global_bits(v) for v in w]
    assert ss[0]^ss[1]^ss[2]^ss[3]^ss[4] == 0
    known.append(sum(v<<(i*len(G)) for i,v in enumerate(ss[:4])))
kb = {}
assert all(independent(k,kb) for k in known)

basis, chosen, row_masks = {}, [], []
for p in [0]+bad:
    pts = probes + ([at(extra[p])] if p in extra else [])
    keep = 0
    for j,w in enumerate(pts):
        assert square_at(prod(w),p)
        # One column puts g in root coordinate i and also in coordinate 4.
        r = sum(hil(g,w[i]*w[4],p) << (i*len(G)+j0)
                for i in range(4) for j0,g in enumerate(G))
        assert all((r&k).bit_count()%2 == 0 for k in known)
        if independent(r,basis):
            keep |= 1<<j
            chosen.append(r)
    row_masks.append(keep)
    print("place, selected probe bits, cumulative rank:",p or "real",keep,len(basis))

cols = sorted(basis)
minor = {}
for r in chosen:
    assert independent(sum(((r>>j)&1)<<i for i,j in enumerate(cols)),minor)
assert len(minor)==43 and nc-len(minor)==len(kb)==5
print("43-by-43 odd minor: probe masks in place order",row_masks,
      "omitted zero-based columns",sorted(set(range(nc))-set(cols)))
print("kernel basis T0,T1,T2,T3,D (hex, four blocks of 12 bits):",
      [f"{k:012x}" for k in known])
print("2-Selmer dimension exactly 5; rank upper bound 1.")
```
