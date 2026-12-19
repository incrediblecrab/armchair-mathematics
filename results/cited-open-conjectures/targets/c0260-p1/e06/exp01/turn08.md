```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

# Compress the winning strategy into explicit coloring words. Recheck
# it using endpoint-induced subgraphs, without the signature search.
def edge(u, v):
    return min(u, v), max(u, v)

def rim(k):
    return tuple(edge(k+i, k+(i+1)%5) for i in range(5))

def valid(E, C):
    for c in range(6):
        F = {e for e,a in zip(E,C) if a == c}
        U = {v for e in F for v in e}
        if len(U) != 2*len(F):
            return False
        if c >= 2 and F != {e for e in E if e[0] in U and e[1] in U}:
            return False
    return True

def strong(c):
    return 0 if c < 2 else 1 << (c-2)

first = ((0,2),(1,3),(4,7),(5,6))
A = ((0,1),(2,3),(4,5),(6,7))
B = ((0,1),(2,3),(4,6),(5,7))
D = ((0,3),(1,2),(4,6),(5,7))
def second(x):
    if x >> 4 in (3,12):
        return A
    return B if (x & 15) in (3,12) else D

def outcomes(P):
    return [x for x in range(256)
            if all(((x >> i) ^ (x >> j)) & 1 for i,j in P)]

def caps(x,y):
    return tuple((1 << ((x >> i) & 1)) | (4 << ((y >> i) & 1))
                 for i in range(8))

cases = [caps(x,y) for x in outcomes(first) for y in outcomes(second(x))]
assert len(set(cases)) == len(cases) == 256

# One pentagon with all five joins temporarily pendant.
halfE = rim(0) + tuple((i,5+i) for i in range(5))
@lru_cache(None)
def half(H):
    domain = []
    for i in range(5):
        allowed = 15
        for v in (i,(i+1)%5):
            if v:
                allowed &= H[v-1]
        domain.append([1]+[c for c in range(2,6) if strong(c)&allowed])
    ans = [[] for _ in range(6)]
    for r in product(*domain):
        for c in range(6):
            if valid(halfE,r+(c,0,0,0,0)):
                ans[c].append((r,strong(r[0])|strong(r[4])))
    return ans

fullE = rim(0)+rim(5)+((0,5),)+tuple((5*b+i,10+4*b+i-1)
                                     for b in (0,1) for i in range(1,5))
wordcover = {}
counts = []
zero = 0
for i,H in enumerate(cases):
    L,R = half(H[:4]),half(H[4:])
    ways = [0]*6
    for c in range(6):
        for r,m in L[c]:
            for t,n in R[c]:
                if m&n:
                    continue
                w = r+t+(c,)
                if w not in wordcover:
                    assert valid(fullE,w+(0,)*8)
                wordcover[w] = wordcover.get(w,0) | (1<<i)
                ways[c] += 1
    assert sum(ways)>0
    counts.append(sum(ways))
    zero += bool(ways[0])
print("exact local coloring counts: histogram",dict(sorted(Counter(counts).items())),
      "cases with X=0",zero,"of 256","distinct words",len(wordcover),flush=True)

# Group words under reflection of either rim fixing X, swapping the
# two pentagons, and a common permutation of the four strong colors.
renames = [(0,1)+p for p in permutations(range(2,6))]
def orbit(w):
    a,b,c = w[:5],w[5:10],w[-1]
    return {tuple(p[v] for v in u+v_+(c,))
            for r in (a,a[::-1]) for t in (b,b[::-1])
            for u,v_ in ((r,t),(t,r)) for p in renames}

seen = set()
protos = {}
for w in sorted(wordcover):
    if w in seen:
        continue
    siblings = orbit(w)
    seen.update(siblings)
    mask = 0
    for s in siblings:
        mask |= wordcover.get(s,0)
    protos[min(siblings)] = mask

remaining = (1<<256)-1
chosen = []
while remaining:
    w = min(protos,key=lambda s:(-(protos[s]&remaining).bit_count(),s[-1]!=0,s))
    new = (protos[w]&remaining).bit_count()
    assert new
    chosen.append(w)
    remaining &= ~protos[w]
    print("prototype",''.join(map(str,w)),"covers",protos[w].bit_count(),
          "new cases",new,flush=True)

# Standalone certificate check: only the printed prototypes, their
# symmetries, the two pairing rules, and the graph definitions are used.
def requirements(w):
    return tuple(strong(w[5*b+i-1])|strong(w[5*b+i])
                 for b in (0,1) for i in range(1,5))
covered = set()
for w in chosen:
    for s in orbit(w):
        assert valid(fullE,s+(0,)*8)
        need = requirements(s)
        covered.update(i for i,H in enumerate(cases)
                       if all((a&b)==a for a,b in zip(need,H)))
assert covered == set(range(256))
print("prototype orbits available",len(protos),"chosen",len(chosen),
      "independently covered",len(covered),flush=True)
```
