```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter
import numpy as np

catalog=[
    ((3602,2437,1610,3348,809,3280,2852,1826,218,213,173,107),
     (201,293,554,1106,2196,3840)),
    ((3618,2437,1802,3220,2856,1425,3968,618,118,213,109,91),
     (213,618,725,746,3968,4032))
]

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def game(cops,rob,cover,t):
    # Ordered cop placements, robber bitsets, both sides may pass.
    # A missing cop edge or extra robber edge weakens only the cops.
    n=len(cops); F=(1<<n)-1
    I=[list(bits(m)) for m in cops]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for axis in range(t):
        sh=[1]*t; sh[axis]=n
        T &= np.array([F^m for m in cover],dtype=np.uint32).reshape(sh)
    rounds=0
    while True:
        D=np.zeros_like(T)
        for v in range(n):
            # rob is symmetric, including the loops.
            D |= ((T>>v)&1)*np.uint32(rob[v])
        for axis in range(t):
            X=np.moveaxis(D,axis,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[ids],axis=0) for ids in I]),0,axis)
        U=T&D
        if np.array_equal(U,T):
            return T,rounds
        T=U; rounds+=1

def quotient(B,masks,family):
    # This applies when all of G-N[v] is the single catalogued component R.
    # 0..11: R. 12: v. Other labels: one representative cop per present trace.
    # The robber can always switch between exterior labels in one turn, even
    # for rep pairs which may actually be nonadjacent. Within an exterior
    # label a cop need not cover that label (multiple nonadjacent twins).
    n=13+len(masks); full=(1<<n)-1; ext=full^8191
    cops=[b|1<<i for i,b in enumerate(B)]+[(1<<12)|ext]+[0]*len(masks)
    for i,m in enumerate(masks,13):
        cops[i]=m|(1<<i)|(1<<12)
        for j in bits(m): cops[j]|=1<<i
    for i,j in C(range(13,n),2):
        if family==0 and masks[i-13] and masks[j-13]:
            # Previously checked: distinct nonempty traces must be adjacent
            # or two cops already win confined to R with v parked.
            cops[i]|=1<<j; cops[j]|=1<<i
    cover=cops[:]
    for i in range(13,n): cover[i]&=~(1<<i)
    rob=cops[:]
    for i in range(13,n): rob[i]|=ext
    return cops,rob,cover

for i,(B,good) in enumerate(catalog):
    count=Counter(); fails=[]; maximal=[]; maxT=None
    for subset in range(1,64):
        masks=[m for j,m in enumerate(good) if subset&(1<<j)]
        # Include an empty-trace class even when it may be absent. Its
        # representative won't be used unless the strategy can realize it.
        for empty in (0,1):
            X=masks+([0] if empty else [])
            cops,rob,cover=quotient(B,X,i)
            T,t=game(cops,rob,cover,3)
            key="robber" if np.all(T) else "cops"
            count[(len(masks),empty,key)]+=1
            if key=="robber": fails.append((subset,empty))
            if subset==63:
                maximal.append((empty,t,int(np.count_nonzero(T)),
                                sum(int(T[a,b,c]).bit_count() for a,b,c in CW(range(len(cops)),3))))
    print("R",i,"quotient counts (nonempty trace types, empty present, winner)",dict(count),
          "full trace sets (empty,iterations,covered ordered placements,unordered evasion states)",
          maximal,"unresolved",fails,flush=True)

# Check the local control from turn 6 for the actual three-cop game as well;
# count paths independently by extending all chordless prefixes.
A=[7680,7204,4874,3220,6696,1618,6560,5704,3652,437,427,347,215]
A=[m|((1<<13) if i==0 else 0) for i,m in enumerate(A)]+[1]
n=len(A); F=(1<<n)-1
N=[m|1<<i for i,m in enumerate(A)]
def extend(q,W,hist):
    v=q[-1]
    if len(q)>1 and q[0]<v: hist[len(q)]+=1
    for w in bits(W&A[v]):
        extend(q+(w,),W&~A[v]&~(1<<w),hist)
hist=Counter()
for v in range(n): extend((v,),F^(1<<v),hist)
print("14-vertex local control, adjacency",A,"induced paths (vertex sets)",sorted(hist.items()))
for t in (2,3):
    T,s=game(N,N,N,t); vals=[int(T[p]) for p in CW(range(n),t)]
    print(t,"cops, placements/evading placements/evading states/strict iterations",
          len(vals),sum(map(bool,vals)),sum(m.bit_count() for m in vals),s,flush=True)
```
