```python
from itertools import combinations
from pysat.examples.hitman import Hitman
import numpy as np

# Extract a compact, reproducible certificate for the requested 5/2 bound.
# Encode each C5 rim law by 12 bits: bit i is 1 for step -1, 0 for +1.
seed = [(0,0,3,1),(0,0,6,3),(1,3,9,3)]
base = [(i,(i+1)%12,1) for i in range(12)] + [e[1:] for e in seed]

def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b

def legal(extra):
    d=np.full((24,24),100,dtype=int)
    np.fill_diagonal(d,0)
    for a,b,L in base+list(extra):
        for j in (0,1):
            u,v=2*a+j,2*b+(j^(L%2))
            d[u,v]=d[v,u]=min(d[u,v],L)
    for k in range(24):
        d=np.minimum(d,d[:,k,None]+d[None,k,:])
    return min(d[i,i^1] for i in range(24))>=7

P=[]; E=[]
for a,b in combinations(range(12),2):
    if b-a in (1,11): continue
    for L in (1,2,3):
        e=(a,b,L)
        if e in base or not legal([e]): continue
        sides=[s for s in (0,1) if not any(t==s and cross(a,b,c,d)
                                           for t,c,d,K in seed)]
        if sides:
            i=len(P); P.append(e); E.extend((s,i) for s in sides)
badpair={(i,j) for i,j in combinations(range(len(P)),2) if not legal([P[i],P[j]])}
assert len(P)==58 and len(badpair)==52
block=[1<<i for i in range(len(E))]
for x,y in combinations(range(len(E)),2):
    s,i=E[x]; t,j=E[y]
    if i==j or tuple(sorted((i,j))) in badpair or (s==t and cross(*P[i][:2],*P[j][:2])):
        block[x]|=1<<y; block[y]|=1<<x

reach=[{0}]
for _ in range(3): reach.append({(r+s)%5 for r in reach[-1] for s in (-1,1)})
words={}; nwalk=0
for word in range(0,4096,2):
    labels=[0]
    for i in range(12):
        labels.append((labels[-1]+1-2*((word>>i)&1))%5)
    def good(e):
        a,b,L=e
        return (labels[b]-labels[a])%5 in reach[L]
    if labels[-1] or not all(good(e[1:]) for e in seed): continue
    nwalk+=1
    m=sum(1<<x for x,(s,i) in enumerate(E) if not good(P[i]))
    words.setdefault(m,word)
laws=[]
for m in sorted(words,key=lambda m:(m.bit_count(),m)):
    if not any((m&z)==z for z in laws): laws.append(m)
assert (nwalk,len(words),len(laws))==(102,102,20)
hits=[sum(1<<j for j,m in enumerate(laws) if m>>x&1) for x in range(len(E))]
universe=(1<<len(E))-1
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m^=v

# Pure integer checker: to avoid a law one must choose a path it rejects.
# Branch on the first selected event rejecting the least flexible remaining law.
def escaping(js):
    nodes=0
    def search(rem,avail):
        nonlocal nodes
        nodes+=1
        if not rem: return 0
        opts=min((laws[j]&avail for j in bits(rem)),key=int.bit_count)
        for x in bits(opts):
            avail &= ~(1<<x)
            ans=search(rem & ~hits[x], avail & ~block[x])
            if ans is not None: return ans | (1<<x)
        return None
    ans=search(sum(1<<j for j in js),universe)
    return ans,nodes

K=len(laws)
hard=[]
with Hitman(bootstrap_with=[list(range(1,K+1))],htype='sorted') as opt:
    while True:
        picked=sorted(j-1 for j in opt.get())
        mask,nodes=escaping(picked)
        if mask is None: break
        for x in range(len(E)):
            if not (mask&block[x]): mask|=1<<x
        assert legal([P[E[x][1]] for x in bits(mask)])
        accepted=sum(1<<j for j,m in enumerate(laws) if not (mask&m))
        assert accepted and not any(accepted>>j&1 for j in picked)
        assert accepted not in hard
        hard.append(accepted)
        opt.hit([j+1 for j in bits(accepted)])

# Independently verify the cardinality lower bound on the selected law bank:
# every smaller bank misses an actual planar odd-girth-seven graph.
r=len(picked)
assert all(any(not (sum(1<<j for j in J)&h) for h in hard)
           for J in combinations(range(K),r-1))
print("page events",len(E),"incompatible event pairs",(sum(x.bit_count() for x in block)-len(E))//2)
print("minimum C5-law cover size",r,"out of",K,"undominated laws;",
      "explicit cover words (hex)",[f"{words[laws[j]]:03x}" for j in picked])
print("complete cover verified by",nodes,"integer branching nodes;",
      "minimum size independently checked against",len(hard),"admissible witnesses")
```
