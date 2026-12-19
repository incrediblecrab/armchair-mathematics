```python
from itertools import product, permutations
from collections import Counter
from time import monotonic

# Test all cyclic sequences of marked boundary fans in the two-ring disk
# from turn 13. Keep all inner-wheel and belt triangles rainbow even when
# none is marked; marking any of those later then preserves a witness.
start = monotonic()
states = [(a,b,j,s) for a,b in permutations((1,2,3),2)
          for j in (0,6-a-b) for s in (0,1)]
idx = {q:i for i,q in enumerate(states)}
size = len(states)

def relation(w):
    # At seam i: colors a=p[i-1], b=p[i], j=junction[i]; flag s
    # promises a neighbor color outside {a,b} from the preceding fan.
    anyrow,turnrow = [0]*size,[0]*size
    for i,(a,b,j,s) in enumerate(states):
        for c in {1,2,3}-{b}:
            for z in (0,6-b-c):
                for middle in product(range(4),repeat=len(w)-1):
                    rim = (j,*middle,z)
                    # Construct the fan, including its actual marked centers.
                    C = [b,*rim]
                    N = [set() for _ in C]
                    for h,marked in enumerate(w):
                        f = (0,h+1,h+2)
                        for v in f: N[v].update(u for u in f if u!=v)
                        if marked:
                            S = {C[v] for v in f}
                            if len(S)!=3: break
                            t = len(C)
                            for v in f: N[v].add(t)
                            N.append(set(f))
                            C.append(6-sum(S))
                    else:
                        end = len(w)+1
                        if any(len({C[u] for u in q})<min(3,len(q)) for v,q in enumerate(N)
                               if v not in (0,1,end)): continue
                        # Spoke b also sees the central hub (color 0) and
                        # the adjacent spokes of colors a,c.
                        if len({0,a,c}|{C[u] for u in N[0]})<3: continue
                        if not s and not ({C[u] for u in N[1]}-{a,b}): continue
                        supported = bool({C[u] for u in N[end]}-{b,c})
                        for promise in range(1+supported):
                            mask = 1<<idx[b,c,z,promise]
                            anyrow[i] |= mask
                            if a!=c: turnrow[i] |= mask
    return tuple(anyrow+turnrow)

def compose(A,B):
    # First half: all paths. Second half: paths on which at least one
    # triple of consecutive spokes uses three colors (satisfying the hub).
    out = [0]*(2*size)
    for i in range(size):
        s,t = A[i],A[i+size]
        while s:
            bit = s&-s
            j = bit.bit_length()-1
            s ^= bit
            out[i] |= B[j]
            out[i+size] |= B[j+size]
            if t&bit: out[i+size] |= B[j]
    return tuple(out)

def subset(A,B):
    return all(not(a&~b) for a,b in zip(A,B))

def minima(D):
    out = {}
    for M in sorted(D,key=lambda M:sum(x.bit_count() for x in M)):
        if not any(subset(Q,M) for Q in out):
            out[M]=D[M]
    return out

def accepts(M):
    return any(M[i+size]&(1<<i) for i in range(size))

# Longer individual fans are dominated by a fan of length at most four,
# using the terminal-profile reductions exhaustively checked in turn 12.
symbols = {}
for k in range(1,5):
    for w in product(range(2),repeat=k):
        symbols.setdefault(relation(w),''.join(map(str,w)))
letters = minima(symbols)
print("distinct local relations",len(symbols),"minimal letters",list(letters.values()),flush=True)
current = {M:(w,) for M,w in letters.items()}
visited = {}
for k in range(1,101):
    print("fans",k,"minimal products",len(current),
          "nonaccepting",sum(not accepts(M) for M in current),
          "elapsed",round(monotonic()-start,2),flush=True)
    if k>=4 and any(not accepts(M) for M in current):
        examples = [w for M,w in current.items() if not accepts(M)]
        print("first failures of sufficient interface, NOT counterexamples:",examples[:6],flush=True)
        break
    sig = frozenset(current)
    if k>=4 and sig in visited and visited[sig]>=4:
        print("accepting closure: first level",visited[sig],"repeats at",k,flush=True)
        break
    if k>=4: visited[sig]=k
    nxt = {}
    for M,q in current.items():
        for L,w in letters.items():
            nxt.setdefault(compose(M,L),q+(w,))
    if len(nxt)>60000 or monotonic()-start>235:
        print("stopping before reducing",len(nxt),"products",flush=True)
        break
    current = minima(nxt)
```
