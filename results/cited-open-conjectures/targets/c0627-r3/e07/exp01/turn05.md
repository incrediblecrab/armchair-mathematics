```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from collections import Counter, deque
from time import monotonic

# Exhaust all maximum packings with an eight-point cap left over.
# Once even one more plane can be packed in R + a subcollection,
# no supercollection is an obstruction.
start = monotonic()
def mask(A):
    return sum(1 << x for x in A)
def points(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def blocks(s, target=0):
    return [mask((a,b,c,e)) for a,b,c in combinations(points(s),3)
            if (e := a^b^c^target) > c and s & (1 << e)]
def two(P):
    return any(not (p&q) for i,p in enumerate(P) for q in P[i+1:])
def three(P):
    return any(two([q for q in P[i+1:] if not (p&q)])
               for i,p in enumerate(P))
def augmentable(S,T):
    # To improve the packing it suffices and is necessary to leave
    # precisely four points. They have XOR T. If T=0 this is simply
    # exact cover by planes; otherwise allow exactly one T-block.
    P = blocks(S)
    by = {v:[] for v in points(S)}
    for p in P:
        for v in points(p):
            by[v].append((p,False))
    if T:
        for p in blocks(S,T):
            for v in points(p):
                by[v].append((p,True))
    @lru_cache(None)
    def cover(s,need):
        if not s:
            return not need
        best = None
        for v in points(s):
            options = [(p,k) for p,k in by[v] if (need or not k) and p&s==p]
            if not options:
                return False
            if best is None or len(options)<len(best):
                best = options
        return any(cover(s^p,need and not k) for p,k in best)
    return cover(S,bool(T))

planes = blocks((1<<64)-1)
for extra in (15,63):
    R0 = [0,1,2,4,8,16,32,extra]
    T = reduce(xor,R0)
    R = mask(R0)
    circ = set(R0) if not T else {0,1,2,4,8,15}
    gens = []
    for group in (sorted(circ),sorted(set(R0)-circ)):
        for a,b in zip(group,group[1:]):
            def f(x): return b if x==a else a if x==b else x
            g = [f(0)]
            for j in range(6):
                col = f(1<<j)^f(0)
                g += [x^col for x in g]
            assert all(g[x]==f(x) for x in R0) and len(set(g))==64
            gens.append(g)
    P = [p for p in planes if not p&R and not two(blocks(R|p))]
    index = {p:i for i,p in enumerate(P)}
    maps = [[index[mask(g[x] for x in points(p))] for p in P] for g in gens]
    def orbit(key):
        seen={key}
        queue=deque([key])
        while queue:
            s=queue.popleft()
            for g in maps:
                nxt=tuple(sorted(g[x] for x in s))
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
        return seen
    def bent_dirs(S):
        h=[0]*64
        for x,y in combinations(points(S),2):
            h[x^y]+=1
        return [d for d in range(1,64) if h[d]==0 and
                all(h[e]==h[e^d] for e in range(1,64) if d!=e)]
    previous=[()]
    adj=[set() for _ in P]
    for k in range(1,9):
        known=set()
        current=[]
        balanced=0
        for key in previous:
            choices=(range(len(P)) if k<=2 else
                     set.intersection(*(adj[i] for i in key)))
            old=R
            for i in key:
                old |= P[i]
            for j in choices:
                if P[j]&old:
                    continue
                new=tuple(sorted((*key,j)))
                if new in known:
                    continue
                S=old|P[j]
                if k==2 and three(blocks(S)):
                    continue
                if k>=3 and augmentable(S,T):
                    continue
                orb=orbit(new)
                assert not known.intersection(orb)
                known.update(orb)
                current.append(new)
                if k==2:
                    for i,l in orb:
                        adj[i].add(l)
                        adj[l].add(i)
                    if bent_dirs(S):
                        balanced+=len(orb)
        print("cap circuit",len(circ),"residual + packed size",8+4*k,
              "nonaugmentable plane collections per fixed cap",len(known),
              "orbits",len(current),
              "bent-compatible" if k==2 else "",balanced if k==2 else "",
              "elapsed",round(monotonic()-start,1),flush=True)
        if not current:
            break
        if k>=3:
            print("  representative planes:",
                  [list(points(P[i])) for i in current[0]],flush=True)
        previous=current
```
