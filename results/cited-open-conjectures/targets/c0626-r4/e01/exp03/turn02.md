```python
from itertools import product, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
import time

# Search for a minimal-rank counterexample in the two-twist family.
# Removing three sites preserves r=1 mod 3; this includes all r=9a+7.
types = [(v,a,b,h) for v in range(3)
         for a,b in combinations_with_replacement(range(3),2) for h in range(3)]
branches = [(0,1),(0,2),(1,0),(1,1),(1,2)]
# The omitted (0,0) branch has only even local lengths.
opts = []
for v,a,b,h in types:
    rows = []
    for eps,t in branches:
        row = tuple(sorted({(p+x+y,(a*x+b*y)%3)
                    for p,x,y in product(range(3),range(2),range(2))
                    if (p-x-y+t*v+eps*h)%3 == 0}))
        assert any(d==2 for d,z in row)
        rows.append(row)
    opts.append(rows)

# Bit 3*d+z means length d, lambda-residue z. Any three identical
# types are deletable, so an irreducible histogram has <=108 sites.
M = sum(1 << (3*d) for d in range(4*(2*len(types)+3)+1))
@lru_cache(80000)
def mul(p,row):
    rot = (p, ((p & (3*M))<<1) | ((p & (4*M))>>2),
              ((p & M)<<2) | ((p & (6*M))>>1))
    q = 0
    for d,z in row:
        q |= rot[z] << (3*d)
    return q

def add(P,j):
    return tuple(mul(p,row) for p,row in zip(P,opts[j]))

def middle(P,n):
    return tuple((p >> (3*(2*n+1-e))) & 7 for p,(e,t) in zip(P,branches))

def witness(layers):
    return any(s & (1<<t) for s,(eps,t) in zip(layers,branches))

start=time.monotonic()
K=len(types)
allbits=(1<<K)-1
initial=(1,)*len(branches)
one=[add(initial,i) for i in range(K)]
pairban=[0]*K
tripleban=[[0]*K for _ in range(K)]
stats=Counter()

# A full three-residue layer in any one branch survives arbitrary
# extensions: take two terms per added site, and absorb their residue.
# A neutral triple lifts any witness from the remaining sites by taking
# six terms with lambda-residue zero in that witness's branch.
for i in range(K):
    for j in range(i,K):
        P=add(one[i],j)
        if 7 in middle(P,2):
            pairban[i] |= 1<<j
            pairban[j] |= 1<<i
            stats["full pairs"]+=1
        for k in range(j,K):
            Q=add(P,k)
            neutral=all((p >> 18)&1 for p in Q)
            full=7 in middle(Q,3)
            if neutral: stats["neutral triples"]+=1
            if full: stats["full triples"]+=1
            if neutral or full:
                for a,b,c in set(permutations((i,j,k))):
                    tripleban[a][b] |= 1<<c
print("preprocessing",dict(stats), "seconds",round(time.monotonic()-start,2),flush=True)

seen=Counter()
tested=Counter()
dynamic_pruned=Counter()
calls=0
class Found(Exception): pass
class Limit(Exception): pass

def dfs(ids,P,allowed):
    global calls
    n=len(ids)
    seen[n]+=1
    calls+=1
    if calls%20000==0 and time.monotonic()-start>235:
        raise Limit
    while allowed:
        bit=allowed & -allowed
        j=bit.bit_length()-1
        Q=add(P,j)
        q=n+1
        layers=middle(Q,q)
        if 7 in layers:
            dynamic_pruned[q]+=1
        else:
            if q%3==1:
                tested[q]+=1
                if not witness(layers):
                    print("ZERO",q,[types[i] for i in ids+(j,)],layers,flush=True)
                    raise Found
            nxt=allowed & ~pairban[j]
            for i in ids:
                nxt &= ~tripleban[i][j]
            dfs(ids+(j,),Q,nxt)
        allowed ^= bit

try:
    dfs((),initial,allbits)
    status="EXHAUSTED"
except Found:
    status="FOUND"
except Limit:
    status="PARTIAL"
print(status,"visited by rank",sorted(seen.items()),
      "irreducibles checked at target ranks",sorted(tested.items()),
      "full-layer prefix prunes",sorted(dynamic_pruned.items()),
      "seconds",round(time.monotonic()-start,2))
```
