```python
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
import time, numpy as np
from scipy.sparse import csr_matrix

# Exhaust every simple binary rank-5 matroid, up to GL(5,2).
# Use the multisets of colored line counts only for pruning; discard a
# candidate only when an actual invertible linear isomorphism is found.
N=32; allpts=(1<<N)-2
lines=[[(u,u^v) for u in range(1,N) if u<(u^v)] for v in range(N)]
def colors(X):
    c=[(X>>i)&1 for i in range(N)]
    for _ in range(2):
        tags=[(c[v],tuple(sorted((min(c[a],c[b]),max(c[a],c[b])) for a,b in lines[v]))) for v in range(1,N)]
        vals=sorted(set(tags))
        ids={v:i for i,v in enumerate(vals)}
        c=[-1]+[ids[tag] for tag in tags]
    return (tuple(sorted(Counter(tags).items())),c)

def iso(a,b):
    # Maintain a linear bijection on an explicitly listed subspace.
    bins=defaultdict(list)
    for i in range(1,N): bins[b[i]].append(i)
    def rec(U,V):
        if len(U)==N: return True
        x=min((i for i in range(1,N) if i not in U),key=lambda i:len(bins[a[i]]))
        S=[u^x for u in U]; expected=[a[s] for s in S]
        for y in bins[a[x]]:
            if y not in V:
                T=[v^y for v in V]
                if [b[t] for t in T]==expected and rec(U+S,V+T): return True
        return False
    return rec([0],[0])

# Easier invariant for sorting into bins; colors() signatures large, so
# hash them. Compare bit membership explicitly as a color in iso().
def classify():
    allrep=[0]; prev=[0]; counts=[1]
    for k in range(1,16):
        by=defaultdict(list); seen=set(); curr=[]
        for X in prev:
            for v in range(1,N):
                if X>>v&1: continue
                Y=X|1<<v
                if Y in seen: continue
                seen.add(Y)
                sig,c=colors(Y)
                c=[(col,(Y>>i)&1) for i,col in enumerate(c)]
                arr=by[hash(sig)]
                if any(iso(d,c) for d in arr): continue
                arr.append(c); curr.append(Y)
        counts.append(len(curr)); prev=curr; allrep+=curr
    print("orbit counts, cardinalities 0 through 15:",counts,flush=True)
    return allrep+[allpts^X for X in allrep]
start=time.monotonic(); reps=classify()

# Compute all flag vectors in the binary projective geometry at once.
levels=[[1]]
for j in range(1,6):
    new=set()
    for b in levels[-1]:
        el=[i for i in range(N) if b>>i&1]
        for v in range(1,N):
            if not (b>>v)&1: new.add(b|sum(1<<(i^v) for i in el))
    levels.append(sorted(new))
inc={(i,j):csr_matrix(np.array([[int(b&a==a) for a in levels[i]] for b in levels[j]],dtype=np.int64))
     for i in range(1,5) for j in range(i+1,6)}
act={1:np.array([[int(bool(b&X)) for X in reps] for b in levels[1]])}
for j in range(2,6): act[j]=(inc[j-1,j]@act[j-1]>=2).astype(np.int64)
full=np.flatnonzero(act[5][0])
f=[np.ones(len(reps),dtype=np.int64)]
chains={}
for m in range(1,16):
    j=m.bit_length(); s=m^(1<<(j-1))
    w=act[j] if s==0 else act[j]*(inc[s.bit_length(),j]@chains[s])
    chains[m]=w; f.append(w.sum(axis=0))
for i in range(4):
    for m in range(16):
        if m>>i&1: f[m]=f[m]-f[m^(1<<i)]
g0=f[15]; g1=f[14]+f[13]+f[11]; g2=f[10]
ratio,X,g=min((Fraction(int(g1[k])**2,4*int(g0[k])*int(g2[k])),reps[k],
               [int(g0[k]),int(g1[k]),int(g2[k])]) for k in full if g2[k])
print("Full-rank orbits",len(full),"minimum exact quadratic ratio",ratio,
      "minimizer bitmask",X,"gamma",g,"g2=0 cases",sum(g2[full]==0),
      "elapsed",round(time.monotonic()-start,1))
```

