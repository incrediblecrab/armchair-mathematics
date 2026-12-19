```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

# Twelve full sites: contract four disjoint full pairs while retaining
# an affinely independent full tetrahedron. Switch the fifth pair among
# its six edges. Exact test for arbitrary placements of the ten remaining
# terms in the 3-dimensional quotient, including coincident projections.
V=list(product(range(5),repeat=3))
def enc(v): return 25*v[0]+5*v[1]+v[2]
tet=(0,25,5,1)
ALL=(1<<125)-1
rep=sum(1<<(125*i) for i in range(15))
capmask=ALL*rep
initial=0
for a in product(range(5),repeat=4):
    if sum(a)<=14 and any(a[i]+a[j]==4 for i,j in combinations(range(4),2)):
        initial |= 1<<(125*sum(a)+enc(a[1:]))
shifts=[]
for v in V:
    ds={}
    for i,p in enumerate(V):
        j=enc(tuple((x+y)%5 for x,y in zip(p,v)))
        ds[j-i]=ds.get(j-i,0)|(1<<i)
    shifts.append([(m*rep,125+d) for d,m in ds.items()])
def add(dp,i,c):
    for _ in range(c):
        shift=0
        for m,n in shifts[i]:
            shift|=(dp&m)<<n
        dp|=shift&capmask
    return dp

# Tetrahedral symmetries that preserve the ordered placement prefix.
Vn=np.array(V)
A=Vn[list(tet)]
maps=[]
for pi in permutations(range(4)):
    B=A[list(pi)]
    maps.append(tuple((((Vn@(B[1:]-B[0])+B[0])%5)@np.array([25,5,1])).tolist()))
from functools import lru_cache
@lru_cache(None)
def branches(stab):
    return [(v,tuple(i for i in stab if maps[i][v]==v),
             len({maps[i][v] for i in stab}))
            for v in range(125) if min(maps[i][v] for i in stab)==v]

for caps in [(3,3,3,1),(3,3,2,2)]:
    hist=Counter();pruned=Counter();examples=[]
    # Lost targets after completing a representative triple with every
    # last-site position. Repeated sites are NOT assumed distinct.
    def rec(dp,sites,stab,mass):
        n=len(sites); remain=sum(caps[n:])
        if any(((dp>>(125*l))&ALL)==ALL for l in range(14-remain,15)):
            hist[0]+=mass*125**(4-n)
            pruned[n]+=1
            return
        if n==4:
            holes=ALL^(dp>>(125*14))
            hist[holes.bit_count()]+=mass
            if len(examples)<4:
                examples.append((sites,[V[i] for i in range(125) if (holes>>i)&1][:8]))
            return
        for v,sub,k in branches(stab):
            rec(add(dp,v,caps[n]),sites+(v,),sub,mass*k)
    # First measure all placements with at most three distinct projections,
    # and try the full four-placement recursion if pruning is sufficient.
    # A full layer before placing the last site certifies all its positions.
    survivors=[];prefixmass=0
    def first(dp,sites,stab,mass):
        global prefixmass
        n=len(sites)
        if any(((dp>>(125*l))&ALL)==ALL for l in range(14-sum(caps[n:]),15)):
            pruned[n]+=1
            hist[0]+=mass*125**(4-n)
            return
        if n==3:
            survivors.append((dp,sites,stab,mass))
            prefixmass+=mass
            return
        for v,sub,k in branches(stab):
            first(add(dp,v,caps[n]),sites+(v,),sub,mass*k)
    first(initial,(),tuple(range(24)),1)
    print("caps",caps,"prefixes not already full",len(survivors),
          "weighted unpruned triples",prefixmass,"of",125**3,flush=True)
    # Precompute the terminal hole set with one OR per possible number
    # picked at the last site. Use five 25-bit rows per translation via
    # cached translate maps; each predecessor layer is translated as a
    # single 125-bit integer.
    short=[[(m&ALL,d-125) for m,d in row] for row in shifts]
    def trans(x,v):
        z=0
        for m,d in short[v]:
            z|=((x&m)<<d) if d>=0 else ((x&m)>>-d)
        return z
    mult=[[enc(tuple(t*a%5 for a in v)) for v in V] for t in range(5)]
    for dp,sites,stab,mass in survivors:
        H=[ALL^((dp>>(125*(14-t)))&ALL) for t in range(caps[-1]+1)]
        for v,sub,k in branches(stab):
            hole=H[0]
            for t in range(1,len(H)):
                hole &= trans(H[t],mult[t][v])
                if not hole:break
            hist[hole.bit_count()]+=mass*k
            if hole and len(examples)<4:
                examples.append(([V[j] for j in sites+(v,)],
                                 [V[i] for i in range(125) if hole>>i&1][:8]))
    assert sum(hist.values())==125**4
    print("four-pairs plus full tetrahedron, ordered placements by #missed targets",
          sorted(hist.items()),"examples (extras in capacity order, first missed targets)",
          examples,flush=True)
```
