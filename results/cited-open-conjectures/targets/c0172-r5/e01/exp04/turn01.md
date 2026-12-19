```python
from itertools import product, permutations
from functools import lru_cache
import numpy as np

# Sector i: H=(h,a_i,a_next), B=(a_i,a_next,b_next), and fan
# triangles (a_i,p_j,p_{j+1}) on a path from b_i to b_next.
# A mask uses bits 0,1 for H,B and bits 2+j for fan triangle j.
# A marked triangle gets its own degree-three vertex.
states = list(product(range(4), repeat=4))
perms = [(0,) + p for p in permutations((1,2,3))]
reps, weights = [], []
for k,s in enumerate(states):
    orb = {tuple(p[x] for x in s) for p in perms}
    if s == min(orb):
        reps.append(k)
        weights.append(len(orb))
assert sum(weights) == 256 and len(reps) <= 64

def three(x,y,z):
    return (x != y) & (x != z) & (y != z)

@lru_cache(None)
def tables(L):
    # Source (u,t,a,b), destination (a,last,c,d). The hub has color 0.
    u,t,a,b,c,d,*inside = np.indices((4,)*(L+5), dtype=np.int16).reshape(L+5,-1)
    path = [b,*inside,d]
    src = ((u*4+t)*4+a)*4+b
    dst = ((a*4+inside[-1])*4+c)*4+d
    def sees3(xs):
        bits = np.bitwise_or.reduce([np.left_shift(1,x) for x in xs])
        return np.isin(bits, [7,11,13,14,15])
    h = np.zeros_like(a)
    return (src,dst,
            [three(h,a,c),three(a,c,d)] +
            [three(a,x,y) for x,y in zip(path,path[1:])],
            sees3([h,u,c,*path]),sees3([u,a,t,inside[0]]),
            [three(a,path[j-1],path[j+1]) for j in range(1,L)])

@lru_cache(None)
def transfer(L,mask,prevH,prevB,prevLast):
    src,dst,rain,atA,atB,atX = tables(L)
    marked = [(mask >> j) & 1 for j in range(L+2)]
    ok = np.ones_like(atA)
    for mark,test in zip(marked,rain):
        if mark: ok &= test
    # Every corner of a marked face sees its other two corners and the
    # inserted missing color. Test untouched corners on original neighbors.
    if not (prevH or prevB or mask): ok &= atA
    if not (prevB or prevLast or marked[2]): ok &= atB
    for j,test in enumerate(atX):
        if not (marked[2+j] or marked[3+j]): ok &= test
    pairs = np.unique(256*dst[ok].astype(np.int32) + src[ok])
    dsts = pairs//256
    targets,offsets = np.unique(dsts,return_index=True)
    return pairs%256,targets,offsets

def diagonal(word):
    # At least one marked H certifies the hub in this experiment.
    assert any(m & 1 for L,m in word)
    x = np.zeros(256,dtype=np.uint64)
    x[reps] = np.array([1<<j for j in range(len(reps))],dtype=np.uint64)
    for i,(L,m) in enumerate(word):
        K,p = word[i-1]
        sources,targets,offsets = transfer(L,m,p&1,(p>>1)&1,(p>>(K+1))&1)
        y = np.zeros_like(x)
        if len(targets):
            y[targets] = np.bitwise_or.reduceat(x[sources],offsets)
        x = y
    return sum(w for j,(k,w) in enumerate(zip(reps,weights)) if (int(x[k])>>j)&1)

for base in (2,3):
    checked = 0
    worst = (257,None)
    zeros = []
    for n in range(3,25):
        lens = [5-base] + [base]*(n-1)
        for hp in ("1","10","100"):
            for bp in ("1","10","01","110","100","0"):
                for f in ("bare","first","last","alternate","all"):
                    word = []
                    for i,L in enumerate(lens):
                        fm = {"bare":0,"first":1,"last":1<<(L-1),
                              "alternate":((1<<(L-1)) if i%2 else 1),
                              "all":(1<<L)-1}[f]
                        m = int(hp[i%len(hp)]) + 2*int(bp[i%len(bp)]) + 4*fm
                        word.append((L,m))
                    v = diagonal(word)
                    checked += 1
                    if v < worst[0]: worst = (v,(n,hp,bp,f))
                    if not v: zeros.append(word)
    print("base length",base,"one exceptional fan; instances",checked,
          "zero diagonals",len(zeros),"minimum diagonal support",worst,
          "first zero",zeros[:1],flush=True)
```
