```python
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import json, time, numpy as np

work = Path("nice18_8tddx2dn")
S = {n: json.loads((work/f"s{n}.json").read_text()) for n in (8,9)}
def profile(s):
    return tuple(tuple(sorted(Counter(m.bit_count() for m in lines).items()))
                 for lines in s)
groups = {}
for n in (8,9):
    g = defaultdict(list)
    for i,s in enumerate(S[n]):
        g[profile(s)].append(i)
    groups[n] = g
    print("Profiles",n,len(g),flush=True)

# For fixed subset sizes (u,v) and p-status h, sum 3-m over all
# surviving determined lines (m>=2), then over all these subsets.
tests = [(u,v,h) for h in (0,1) for u in range(2-h,9) for v in range(2-h,10)]
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def line(a,b,hasp):
    return np.array([
        sum((3-i-j-h*hasp)*C(a,i)*C(8-a,u-i)*C(b,j)*C(9-b,v-j)
            for i in range(a+1) for j in range(b+1) if i+j+h*hasp>=2)
        for u,v,h in tests],dtype=np.int64)
ordinary=line(1,1,0)
threshold=np.array([3*C(8,u)*C(9,v) for u,v,h in tests],dtype=np.int64)
def contribution(n,prof):
    par,fin=prof
    ans=np.zeros_like(ordinary)
    for k,c in par:
        ans+=c*(line(k,0,1) if n==8 else line(0,k,1))
    for k,c in fin:
        ans+=c*((line(k,1,0) if n==8 else line(1,k,0))-k*ordinary)
    return ans
P={n:list(groups[n]) for n in (8,9)}
V={n:np.stack([contribution(n,p) for p in P[n]]) for n in (8,9)}
base=72*ordinary-threshold
prof_pairs=[]
for r,row in enumerate(V[8]):
    for b in np.flatnonzero(np.all(V[9]+row+base>=0,axis=1)):
        prof_pairs.append((r,int(b)))
total=sum(len(groups[8][P[8][r]])*len(groups[9][P[9][b]]) for r,b in prof_pairs)
print("Passing averaged Melchior: profile pairs",len(prof_pairs),"labeled-catalog pairs",total,flush=True)

# Independently necessary: every rank-three restriction to one skeleton
# (with or without p) satisfies Melchior. Rank<=2 iff contained in a line.
@lru_cache(None)
def mono_ok(n,i):
    par,fin=S[n][i]
    lines=[m|(1<<n) for m in par]+fin
    subs=np.arange(1<<(n+1),dtype=np.int32)
    bc=np.array([int(m).bit_count() for m in subs],dtype=np.int16)
    score=np.zeros(len(subs),dtype=np.int16)
    rank3=bc>=3
    for m in lines:
        k=bc[subs&m]
        score+=np.where(k>=2,3-k,0).astype(np.int16)
        rank3 &= (subs & ~m)!=0
    return bool(np.all(score[rank3]>=3))

# A finite k-secant must fit at its owner after accounting for the
# distinct opposite owners of the secants through that point.
# At least two free cells per owner are needed for its own unsafety.
@lru_cache(None)
def capacity(n,i):
    return tuple(sorted(17-n-sum((m>>x)&1 for m in S[n][i][1]) for x in range(n)))
def pack_bound(n,i,prof):
    cap=capacity(n,i)
    fin=prof[1]
    if sum(k*c for k,c in fin)>sum(cap):
        return False
    for k,_ in fin:
        if sum(c for l,c in fin if l>=k)>sum(a//k for a in cap):
            return False
    return True

result=[]
nmono=0
for r,b in prof_pairs:
    pr,pb=P[8][r],P[9][b]
    R=[i for i in groups[8][pr] if mono_ok(8,i)]
    B=[j for j in groups[9][pb] if mono_ok(9,j)]
    nmono+=len(R)*len(B)
    R=[i for i in R if pack_bound(8,i,pb)]
    B=[j for j in B if pack_bound(9,j,pr)]
    result.extend(product(R,B))
(work/"pairs.json").write_text(json.dumps(result,separators=(",",":")))
print("After one-color restriction tests:",nmono,"after owner-capacity bounds:",len(result))
print("Distinct skeletons left:",len(set(i for i,j in result)),len(set(j for i,j in result)))
print("First surviving pairs in this reconstruction:",result[:12],flush=True)
```
