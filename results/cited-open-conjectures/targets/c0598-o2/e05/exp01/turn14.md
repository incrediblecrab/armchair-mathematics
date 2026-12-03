```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
import numpy as np

# Can the last two order-12 cores be excluded without *any* bound on
# the ambient degree? Assume the core H is the whole of G-N[v].
# In a fold-free completion each x in N(v) must touch H (else x
# folds onto v), and the intersection of all its attachment masks
# must be empty (else v folds onto a vertex of H). Repetitions cannot
# change that intersection. Test every minimal empty-intersection
# subfamily, with every possible graph on its representatives.
cores = [
    (738,1413,1610,916,1256,1809,2325,2075,2154,2093,2102,1984),
    (362,1221,1802,661,1256,1809,2579,2330,2213,2156,2102,1984)
]
Hmask = (1 << 12)-1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(x,free,left):
        opts = A[x] & free
        if left==1:
            return bool(opts)
        newfree = free & ~A[x]
        return any(go(i,newfree,left-1) for i in bits(opts))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))

def fp(A,region,k):
    n = len(A)
    B = np.array([a | 1<<i for i,a in enumerate(A)],dtype=np.uint32)
    S = np.full((n,)*k,region,dtype=np.uint32)
    for i in range(k):
        S &= ~B.reshape((1,)*i+(n,)+(1,)*(k-1-i))
    ix = np.array([i for b in B for i in bits(int(b))])
    off = np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    split = n//2
    def tab(bs):
        row = [0]
        for b in bs:
            row += [t|int(b) for t in row]
        return np.array(row,dtype=np.uint32)
    lo,hi = tab(B[:split]),tab(B[split:])
    while True:
        reach = lo[S&((1<<split)-1)] | hi[S>>split]
        for ax in range(k):
            reach = np.bitwise_and.reduceat(np.take(reach,ix,axis=ax),off,axis=ax)
        T = S&reach
        if np.array_equal(T,S):
            v = S[tuple(np.array(list(combinations_with_replacement(range(n),k))).T)]
            return sum(int(m).bit_count() for m in v),int(np.count_nonzero(v)),len(v)
        S = T

def intersection(ms):
    ans = Hmask
    for m in ms:
        ans &= m
    return ans

for H in cores:
    assert not p6(H)
    # Index 12 is v; all following vertices are neighbors of v.
    root = ext(H,0)
    good = []
    compatible = 0
    for m in range(1,Hmask+1):
        A = ext(root,m|(1<<12))
        if p6(A):
            continue
        compatible += 1
        _,win,total = fp(A,Hmask,2)
        if win==total:
            good.append(m)
    families = [ms for s in range(1,len(good)+1) for ms in combinations(good,s)
                if not intersection(ms) and all(intersection(ms[:i]+ms[i+1:]) for i in range(s))]
    print("Core:",H,"individually P6-compatible:",compatible,"restricted-game survivors:",good,
          "minimal empty-intersection families:",families,flush=True)
    stats = Counter()
    survivors = []
    for ms in families:
        s = len(ms)
        # Repetition of a mask outside these selected representatives
        # cannot invalidate either an induced path here or a cop strategy
        # against a robber confined to H.
        graphs = [root]
        for j,m in enumerate(ms):
            graphs = [T for G in graphs for adj in range(1<<j)
                      if not p6(T:=ext(G,m|(1<<12)|(adj<<13)))]
        stats["edge assignments before path pruning"] += 1<<(s*(s-1)//2)
        stats["P6-free assignments"] += len(graphs)
        for G in graphs:
            states,openings,total = fp(G,Hmask,2)
            if openings<total:
                stats["guard v plus two mobile cops win"] += 1
                continue
            stats["restricted game survives"] += 1
            F = (1<<len(G))-1
            full3 = fp(G,F,3)
            survivors.append((ms,tuple(a>>13 for a in G[13:]),(states,openings,total),full3))
            if full3[1]==full3[2]:
                print("FULL COUNTEREXAMPLE candidate adjacency masks:",G,
                      "full three-cop fixed point:",full3,flush=True)
    print("Minimal-family results:",dict(stats),"survivors (masks, interattachment rows, confined fp2, full fp3):",
          survivors,flush=True)
```
