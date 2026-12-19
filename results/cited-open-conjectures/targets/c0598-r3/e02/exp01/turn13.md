```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

pairs = list(combinations(range(5), 2))
anchor = [41, 82, 133, 266, 532]

def graph(p):
    bags = []
    for i, j in pairs:
        core = (1 << i) | (1 << j)
        B = [core | (1 << (5+t)) for t in (i, j)]
        if (i,j) == (0,1):
            B.extend(core | (1 << (10+t)) for t in range(p))
        bags.append(B)
    V = sum(bags, [])
    assert len(V) == len(set(V)) and set(anchor) <= set(V)
    owner = [i for i,B in enumerate(bags) for _ in B]
    N = [{j for j,y in enumerate(V) if not x&y} for x in V]
    assert all((j in N[i]) == set(pairs[a]).isdisjoint(pairs[b])
               for i,a in enumerate(owner) for j,b in enumerate(owner))
    return V, owner, N

def pathcounts(N):
    counts = [0]*7
    A = [sum(1<<j for j in X) for X in N]
    def visit(v, free, k):
        counts[k] += 1
        if k == 6: return
        cand = A[v] & free
        rest = free & ~A[v]
        while cand:
            b = cand & -cand
            visit(b.bit_length()-1, rest, k+1)
            cand ^= b
    for v in range(len(N)):
        visit(v, ((1<<len(N))-1) ^ (1<<v), 1)
    return [counts[1]]+[x//2 for x in counts[2:]]

def exact(p,k):
    V, owner, N = graph(p)
    n = len(V)
    base = [owner.index(i) for i in range(10)]
    M = [sorted(B|{i}) for i,B in enumerate(N)]

    @lru_cache(None)
    def canon(C,r):
        rb = owner[r] if r>=0 else -1
        bybag = {}
        for v in C:
            bybag.setdefault(owner[v],Counter())[v] += 1
        D = []
        for b,S in sorted(bybag.items()):
            w = base[b]
            if b==rb:
                D.extend([w]*S.pop(r,0))
                w += 1
            for z in sorted(S.values(),reverse=True):
                D.extend([w]*z)
                w += 1
        return tuple(D), base[rb] if r>=0 else -1

    states = sorted({canon(C,r) for C in combinations_with_replacement(range(n),k)
                     for r in range(n)})
    index = {x:i for i,x in enumerate(states)}
    E,F,cap = [],[],[]
    for C,r in states:
        E.append({index[canon(tuple(sorted(D)),r)] for D in product(*(M[c] for c in C))})
        F.append({index[canon(C,w)] for w in M[r]})
        cap.append(r in C)
    W = cap.copy()
    rank = [0 if x else -1 for x in W]
    step = 0
    while True:
        robberturn = [x or all(W[j] for j in f) for x,f in zip(cap,F)]
        W2 = [x or any(robberturn[j] for j in e) for x,e in zip(cap,E)]
        if W2 == W: break
        step += 1
        for i in range(len(W)):
            if W2[i] and not W[i]: rank[i] = step
        W = W2

    trap = {i for i,w in enumerate(W) if not w}
    assert all(not cap[i] and all(not cap[j] and F[j]&trap for j in E[i]) for i in trap)
    placements = {}
    for i,(C,r) in enumerate(states):
        placements.setdefault(canon(C,-1)[0],[]).append(i)
    wins = [max(rank[i] for i in Z) for Z in placements.values() if all(W[i] for i in Z)]
    ans = (len(states),len(trap),len(placements),len(wins),min(wins,default=None))
    canon.cache_clear()
    return ans

cache = {}
for p in range(15):
    V,owner,N = graph(p)
    paths = pathcounts(N)
    assert paths[4]>0 and paths[5]==0
    M = [sum(1<<j for j in (B|{i})) for i,B in enumerate(N)]
    U = (1<<len(V))-1
    assert not any(M[a]|M[b]|M[c]==U for a,b,c in combinations(range(len(V)),3))
    D = next((q for q in combinations(range(len(V)),4)
              if M[q[0]]|M[q[1]]|M[q[2]]|M[q[3]]==U),None)
    assert D is not None
    res = []
    for k in (2,3):
        # The largest bag has p+2 labels. A cop half-move uses at most
        # 2k+1 labels total, and a robber half-move uses at most k+2.
        key = (min(p,2*k-1),k)
        if key not in cache: cache[key] = exact(*key)
        res.append(cache[key])
    assert res[0][3]==0 and res[1][1]==0 and res[1][-1]>=2
    print("p",p,"P1..P6",paths,"dominating four",[V[i] for i in D],
          "(cop-turn orbits, trap, placements, winning placements, best worst turns)",*res,flush=True)
```
