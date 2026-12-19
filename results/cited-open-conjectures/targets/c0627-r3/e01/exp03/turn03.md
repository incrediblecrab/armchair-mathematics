```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# K5, all q. If none of the five K4s works, then in each K4 one can
# choose one edge of each opposite pair whose total deficit exceeds half
# the global deficit. Can those five strict inequalities coexist?
E5 = list(combinations(range(5), 2))
groups = []
for i,j,k,l in combinations(range(5), 4):
    pairs = [((i,j),(k,l)), ((i,k),(j,l)), ((i,l),(j,k))]
    groups.append([sum(1 << E5.index(e) for e in t) for t in product(*pairs)])
hist = Counter()
unresolved = []
for family in product(*groups):
    if any(not (a & b) for a,b in combinations(family,2)):
        hist["two disjoint triples"] += 1
    elif any(not ((a&b&c)|(a&b&d)|(a&c&d)|(b&c&d))
             for a,b,c,d in combinations(family,4)):
        hist["four triples, edge load at most two"] += 1
    else:
        unresolved.append(family)
print("K5 all-q strict-obstruction systems:", dict(hist),
      "unresolved:", len(unresolved), unresolved[:2], flush=True)

# Attempt a single certificate for K6 for EVERY q >= 11.
# Set a_e=floor(6*m_e/q). Then a_e<=5 and
# sum(a_e)>=51-21/q, hence >=50. By monotonicity test exact sum 50.
# If G(a) has H=sum h and, for all disjoint A,B,
# 6*(h(A)-h(B)) + d_{G(a)-A}(B) >= max(0, components(U)-1),
# the same bound holds at exponent q>=6 in capacities ceil(q*a_e/6):
# the left side is at least q/6 times its old value. The number of
# odd components is <= components(U) and has the parity of the lhs.
# Globally isolated vertices can be ignored provided their height is 0.
D, S = 6, 50
E = list(combinations(range(6),2))
P = [tuple(E.index(tuple(sorted((p[i],p[j])))) for i,j in E)
     for p in permutations(range(6))]
bits = np.array([[(s>>i)&1 for i in range(6)] for s in range(64)],
                dtype=np.int16)
cuts = sorted(((a,b) for a in range(64) for b in range(64) if not a&b),
              key=lambda ab:(ab[0].bit_count()+ab[1].bit_count(),
                             ab[0].bit_count()))
A,B = np.array(cuts).T
U = 63^(A|B)
I,J = np.array(E).T
cost = bits[B][:,I]*(1-bits[A][:,J])+bits[B][:,J]*(1-bits[A][:,I])
vv = [v for v in product(range(5),repeat=6) if sum(v)==10]
n10 = len(vv)
vv.extend(v for v in product(range(5),repeat=6) if sum(v)==12)
n12 = len(vv)-n10
heights = np.array(vv,dtype=np.int16)
hs = heights @ bits.T
diff = (hs[:,A]-hs[:,B]).T.copy()
def maskof(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
lookup = [maskof(r>=t) for r in diff for t in range(-12,14)]
offset = 26*np.arange(len(cuts)) + 12
all10 = (1<<n10)-1
all12 = ((1<<n12)-1)<<n10

@lru_cache(None)
def correction(s):
    adj = [0]*6
    for t,(i,j) in enumerate(E):
        if s>>t&1:
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    active = sum(1<<i for i in range(6) if adj[i])
    cor = []
    for u in range(64):
        left = u & active
        number = 0
        while left:
            reach = left & -left
            todo = reach
            while todo:
                x = todo & -todo
                todo ^= x
                extra = adj[x.bit_length()-1] & left & ~reach
                reach |= extra
                todo |= extra
            number += 1
            left ^= reach
        cor.append(max(0,number-1))
    return np.array(cor,dtype=np.int16)[U]

def attain(m, want):
    m = np.array(m,dtype=np.int16)
    s = sum(1<<i for i in np.flatnonzero(m).tolist())
    c = cost@m
    t = np.clip(-((c-correction(s))//D),-12,13)
    allowed = (all10 if want&1 else 0)|(all12 if want&2 else 0)
    for idx in (offset+t).tolist():
        allowed &= lookup[idx]
        if not allowed:
            return 0
    return int(bool(allowed&all10))+2*int(bool(allowed&all12))

@lru_cache(None)
def ways(n,r,d):
    if r<0 or r>n*d:
        return 0
    if n==0:
        return 1
    return sum(ways(n-1,r-j,d) for j in range(min(r,d)+1))

@lru_cache(maxsize=180000)
def move(p,mask):
    orig=mask
    out=0
    while mask:
        x=mask&-mask
        mask ^= x
        out |= 1<<P[p][x.bit_length()-1]
    return out

deadline = time.monotonic()+225
count = Counter()
misses = []
class Stop(Exception):
    pass
def search(fixed,free,r,d,group,mult,want):
    count["nodes"] += 1
    if count["nodes"]%512==0 and time.monotonic()>deadline:
        raise Stop("time limit")
    n=len(free)
    d=min(d,r)
    m=fixed.copy()
    for i in free:
        m[i]=D-1-d
    missing=want & ~attain(m,want)
    if not missing:
        count["certified"] += mult*ways(n,r,d)
        return
    if r==n*d:
        count["uncertified"] += mult
        misses.append((m,missing,mult))
        if len(misses)>=30:
            raise Stop("30 uncertified orbits")
        return
    for k in range(min(n,r//d)+1):
        if r-k*d>(n-k)*(d-1):
            continue
        seen=set()
        for choice in combinations(free,k):
            mask=sum(1<<i for i in choice)
            if mask in seen:
                continue
            if k and len(group)>1:
                images=[move(p,mask) for p in group]
                orb=set(images)
                seen.update(orb)
                sub=tuple(p for p,v in zip(group,images) if v==mask)
                size=len(orb)
            else:
                sub,size=group,1
            g=fixed.copy()
            for i in choice:
                g[i]=D-1-d
            rest=tuple(i for i in free if not(mask>>i&1))
            search(g,rest,r-k*d,d-1,sub,mult*size,missing)

r=15*(D-1)-S
total=ways(15,r,D-1)
try:
    search([0]*15,tuple(range(15)),r,D-1,tuple(range(720)),1,3)
    assert count["certified"]+count["uncertified"]==total
    status="exhaustive"
except Stop as exc:
    status=str(exc)
print("K6 uniform grid (denominator, minimum sum):", (D,S), status,
      "total labelled:", total, dict(count),
      "unprocessed:", total-count["certified"]-count["uncertified"])
print("first uncertified coarse lower bounds (NOT counterexamples);"
      " missing mask 1=H10, 2=H12:", misses[:3])
```
