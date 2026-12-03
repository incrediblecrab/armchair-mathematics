```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
rng = Random(42213)
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
block = int("55295ebbc1a0570",16)

def graph(n,m):
    B = np.zeros((n,n),dtype=np.bool_)
    for t,(i,j) in enumerate(combinations(range(n),2)):
        B[i,j] = B[j,i] = not (m>>t & 1)
    return B

def mask(B):
    return sum(1<<t for t,(i,j) in enumerate(combinations(range(len(B)),2)) if not B[i,j])

def audit(B):
    n = len(B)
    red = {p for p in combinations(range(n),2) if not B[p]}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
    P = [A for A in combinations(range(n),6) for a,b,c,d,e,f in [A]
         if all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))]
    return K,P

def erase(B,indices):
    keep = [i for i in range(len(B)) if i not in indices]
    return B[np.ix_(keep,keep)]

def insert(B,pos,neighbors):
    n = len(B)
    keep = [i for i in range(n+1) if i!=pos]
    G = np.zeros((n+1,n+1),dtype=np.bool_)
    G[np.ix_(keep,keep)] = B
    G[pos,keep] = G[keep,pos] = neighbors
    return G

path = ((0,5),(1,5),(1,4),(2,4),(2,3))
@lru_cache(None)
def tables(n):
    four = np.array(list(combinations(range(n),4)),dtype=np.int16)
    five = np.array(list(combinations(range(n),5)),dtype=np.int16)
    kidx = [four[:,a]*n+four[:,b] for a,b in combinations(range(4),2)]
    kmask = np.sum(np.uint32(1)<<four.astype(np.uint32),axis=1,dtype=np.uint32)
    roles = []
    for r in range(6):
        # The new vertex can occupy rank r throughout a consecutive range of gaps.
        lo = five[:,r-1]+1 if r else np.zeros(len(five),dtype=int)
        hi = five[:,r] if r<5 else np.full(len(five),n)
        gaps = (np.left_shift(np.uint32(1),(hi+1).astype(np.uint32)) -
                np.left_shift(np.uint32(1),lo.astype(np.uint32)))
        ix = lambda a: a-int(a>r)
        old = [five[:,ix(a)]*n+five[:,ix(b)] for a,b in path if r not in (a,b)]
        nbr = sorted(ix(b if a==r else a) for a,b in path if r in (a,b))
        x,y = five[:,nbr[0]],five[:,nbr[-1]]
        roles.append((old,x*n+y,gaps))
    return four,kidx,kmask,roles

def extension_data(B):
    # For a fixed valid core, all K5 clauses for an inserted vertex are
    # positive four-clauses. All AP6 clauses are negative units or pairs.
    n = len(B)
    four,kidx,kmask,roles = tables(n)
    flat = B.ravel()
    red4 = ~np.logical_or.reduce([flat[z] for z in kidx])
    forbidden = np.zeros(n*n,dtype=np.uint32)
    for old,p,gaps in roles:
        ok = np.logical_and.reduce([flat[z] for z in old])
        np.bitwise_or.at(forbidden,p[ok],gaps[ok])
    return four[red4],kmask[red4],forbidden.reshape(n,n)

stats = Counter()
def extensions(B, exhaustive):
    n = len(B)
    four,kmask,F = extension_data(B)
    diagonal = F.diagonal()
    pp = list(range(n+1))
    rng.shuffle(pp)
    count = 0
    base_cl = None
    for pos in pp:
        bit = np.uint32(1<<pos)
        banned = np.flatnonzero(diagonal & bit).tolist()
        allowed = ((1<<n)-1)^sum(1<<i for i in banned)
        if np.any((kmask & np.uint32(allowed))==0):
            stats[n,"unit-rejected gaps"]+=1
            continue
        if base_cl is None:
            base_cl = (four+1).tolist()
        ii,jj = np.nonzero(np.triu((F & bit)!=0,1))
        m = [[-i-1] for i in banned]+[[-i-1,-j-1] for i,j in zip(ii.tolist(),jj.tolist())]
        with Solver(name="g4",bootstrap_with=base_cl,with_proof=True) as s:
            s.append_formula(m)
            density = rng.uniform(.14,.66)
            s.set_phases([i if rng.random()<density else -i for i in range(1,n+1)])
            if not s.solve():
                stats[n,"SAT-rejected gaps"]+=1
                continue
            yes = {v for v in s.get_model() if v>0}
            count+=1
            stats[n,"satisfiable gaps"]+=1
            yield insert(B,pos,[i+1 in yes for i in range(n)])
            if not exhaustive: return
    if not count:
        stats[n,"nonextendible cores"]+=1

# Cross-check the insertion constraints independently: for each gap and
# several new rows, compare the predicted presence of forbidden copies to
# direct vertex-set enumeration. Use a valid induced subgraph of the seed.
S = graph(25,seed)
small = S[:12,:12].copy()
assert audit(small)==(0,[])
four,km,F = extension_data(small)
for pos in range(13):
    for _ in range(8):
        nb = [bool(rng.getrandbits(1)) for i in range(12)]
        bits = sum(1<<i for i,b in enumerate(nb) if b)
        k = int(np.sum((km & np.uint32(bits))==0))
        pp = any(nb[i] and nb[j] and (int(F[i,j])>>pos)&1
                 for i in range(12) for j in range(i,12))
        k0,p0 = audit(insert(small,pos,nb))
        assert k==k0 and pp==bool(p0)
print("independent insertion-encoding checks:",13*8,flush=True)

K,P = audit(S)
assert K==0 and len(P)==1
initial = [erase(S,[v]) for v in P[0]]
D = np.zeros((24,24),dtype=np.bool_)
D[:12,:12] = D[12:,12:] = graph(12,block)
initial.append(D)
assert all(audit(B)==(0,[]) for B in initial)
pool = initial[:]
seen = {mask(B) for B in pool}
tested = set()
model = None
step = 0
end = start+237
while monotonic()<end:
    B = pool[step] if step<len(initial) else rng.choice(pool)
    step += 1
    key = mask(B)
    if key not in tested:
        tested.add(key)
        model = next(extensions(B,True),None)
        if model is not None: break
    # Walk on valid ordered 24-vertex graphs by deleting and regrowing
    # one to six vertices. Regrowth can change both order and edge colors.
    d = rng.choices((1,2,3,4,5,6),weights=(22,27,22,14,9,6))[0]
    B = erase(B,rng.sample(range(24),d))
    for _ in range(d):
        B = next(extensions(B,False),None)
        if B is None: break
    if B is None: continue
    key = mask(B)
    if key in seen: continue
    seen.add(key)
    model = next(extensions(B,True),None)
    tested.add(key)
    if model is not None: break
    if len(pool)<700:
        pool.append(B)
    else:
        pool[rng.randrange(len(initial),len(pool))] = B

print("walk iterations",step,"distinct valid 24-colorings exhaustively scanned or yielding model",
      len(tested),"gap outcomes at 24",{k:v for (n,k),v in stats.items() if n==24},
      "elapsed",round(monotonic()-start,1),flush=True)
if model is not None:
    K,P = audit(model)
    print("25 DIRECT",hex(mask(model)),"red K5",K,"/",comb(25,5),
          "blue AP6",len(P),"/",comb(25,6),flush=True)
    assert K==0 and not P
    pool25 = [model]
    tested25 = set()
    while monotonic()<start+283:
        B = rng.choice(pool25)
        key = mask(B)
        if key not in tested25:
            tested25.add(key)
            big = next(extensions(B,True),None)
            if big is not None:
                K,P = audit(big)
                print("26 DIRECT",hex(mask(big)),"red K5",K,"/",comb(26,5),
                      "blue AP6",len(P),"/",comb(26,6),flush=True)
                assert K==0 and not P
                break
        d = rng.randrange(1,5)
        B = erase(B,rng.sample(range(25),d))
        for _ in range(d):
            B = next(extensions(B,False),None)
            if B is None: break
        if B is not None and mask(B) not in tested25: pool25.append(B)
    print("distinct 25-cores tested for extension to 26:",len(tested25),flush=True)
```
