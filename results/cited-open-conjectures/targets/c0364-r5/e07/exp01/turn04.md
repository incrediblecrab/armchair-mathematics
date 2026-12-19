```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()

def tableaux(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return []
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for v in range(lo,min(hi,i+1)+1):
            t=v-1
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=v; used[t]+=1
            visit(k+1)
            used[t]-=1
            if len(out)==cap: return
    visit(0)
    return out

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    C={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    sizes={}
    for i in S: sizes.setdefault(sum(P[i]),[]).append(i)
    for u,i in enumerate(S):
        for j in S[u:]:
            for k in sizes.get(sum(P[i])+sum(P[j]),()):
                if len(tableaux(P[i],P[j],P[k],2))==1:
                    w=tuple(9-x for x in k[::-1])
                    H.append(C[i]+C[j]+C[w])
                    if i!=j: H.append(C[j]+C[i]+C[w])
H=np.ascontiguousarray(np.array(H,dtype=np.int16).T)
assert H.shape==(21,8499)

bits=[tuple(j for j in range(7) if m>>j&1) for m in range(128)]
cost=[sum((b-a)*(b-a-1)//2 for a,b in zip((-1,)+z,z+(7,))) for z in bits]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

def partitions(x):
    weights=[tuple(sum(x[7*i+j:7*i+7]) for j in range(8)) for i in range(3)]
    d,rest=divmod(sum(map(sum,weights)),8)
    assert not rest
    # S3 tensor symmetry: minimize the number of cells traversed by LR.
    a,b,c=sorted(weights,key=sum,reverse=True)
    b,c=c,b
    nu=tuple(d-y for y in c[::-1])
    assert nu[-1]>=0
    return a,b,nu

colweight=tuple(i%7+1 for i in range(21))
delta={():np.zeros(8499,dtype=np.int16)}
residue={():0}
splits={():()}
for e in range(1,4):
    for z in combinations_with_replacement(range(21),e):
        delta[z]=delta[z[:-1]]+H[z[-1]]
        residue[z]=(residue[z[:-1]]+colweight[z[-1]])%8
        pairs=set()
        for mask in range(1,1<<e):
            residual=tuple(v for j,v in enumerate(z) if mask>>j&1)
            if residue[residual] or delta[residual].min()<0: continue
            left=tuple(v for j,v in enumerate(z) if not (mask>>j&1))
            pairs.add(left)
        splits[z]=tuple(pairs)

# Exhaust all strict boundaries with <=3 excess units over the required
# positive gaps. Decomposability here is an unbounded, exact test:
# every nonzero closed residual must fit coordinatewise into those units.
shells=Counter(); counts=Counter(); first=Counter(); missed=[]; samples={}
low=[]; numstrict=0
for ip,p in enumerate(pats):
    inds=tuple(7*i+j for i,m in enumerate(p) for j in bits[m])
    base=np.sum(H[list(inds)],axis=0,dtype=np.int16)
    rem=(-sum(colweight[i] for i in inds))%8
    strict=set(); first_shell=None
    for e in range(4):
        for z in combinations_with_replacement(inds,e):
            if residue[z]!=rem or np.min(base+delta[z])<8: continue
            numstrict+=1
            strict.add(z)
            if any(left in strict for left in splits[z]): continue
            if first_shell is None: first_shell=e
            shells[e]+=1
            x=[0]*21
            for i in inds+z: x[i]+=1
            tr=partitions(x)
            tabs=tableaux(*tr)
            counts[e,len(tabs)]+=1
            if e not in samples: samples[e]=(p,z,tr,tabs)
            if len(tabs)<4: low.append((p,z,tr,tabs))
    if first_shell is None: missed.append(p)
    first[first_shell]+=1
    if ip in (2999,6999):
        print("progress",ip+1,"strict",numstrict,"minimal",sum(shells.values()),
              "elapsed",round(time.monotonic()-start,1),flush=True)

print("strict boundaries in shells",numstrict,"degree-one generators by excess",sorted(shells.items()))
print("capped tableau counts (excess,count):",sorted(counts.items()))
print("least excess seen per orbit",dict(first))
print("missed orbits by positive gaps",sorted(Counter(sum(map(int.bit_count,p)) for p in missed).items()))
print("sample exact nonbinary degree-one generator and tableaux",samples.get(2))
print("below-four generators",len(low),low[:6])
print("elapsed",round(time.monotonic()-start,1))
```
