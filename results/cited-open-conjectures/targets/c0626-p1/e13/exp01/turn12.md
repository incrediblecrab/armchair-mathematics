```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
import numpy as np

# Classify dependent six-double cores rather than projecting them as if
# every matching had rank three. The ordered core is the affine image of
# 0,e1,...,e5, so its affine type is its relation space modulo S6.
pw = 3**np.arange(5)
v = np.arange(243)[:,None]//pw % 3
V = np.column_stack((v, -v.sum(axis=1)%3))
neg = (-v%3)@pw
add = ((v[:,None]+v[None,:])%3)@pw
dirs = np.flatnonzero(np.arange(243)<neg)
perm = np.array(list(permutations(range(6))))
act = (V[:,perm][:,:,:5]@pw).T
D = np.array([0,1,3,9,27,81])
sig = int((v[D].sum(axis=0)%3)@pw)
def match(s):
    if not s:
        yield ()
    for i in range(1,len(s)):
        for t in match(s[1:i]+s[i+1:]):
            yield ((s[0],s[i]),)+t
M = list(match(tuple(range(6))))
L = [np.flatnonzero(np.all([(V[:,a]+V[:,b])%3==0 for a,b in m],axis=0))
     for m in M]
U = np.unique(np.concatenate(L))
six = np.unique(add[sig,U])
# Independently verify the six-term set directly from the 12 indexed doubles.
check = np.unique((v[np.repeat(D,2)[np.array(list(combinations(range(12),6)))]]
                   .sum(axis=1)%3)@pw)
assert np.array_equal(check,six) and len(U)==141 and len(M)==15

def subspaces(r):
    for piv in combinations(range(5),r):
        cells = [(i,j) for i,a in enumerate(piv) for j in range(a+1,5) if j not in piv]
        for x in product(range(3),repeat=len(cells)):
            B=np.zeros((r,5),dtype=int)
            for i,j in enumerate(piv): B[i,j]=1
            for (i,j),k in zip(cells,x): B[i,j]=k
            coeff=np.array(list(product(range(3),repeat=r)),dtype=int).reshape(3**r,r)
            yield tuple(sorted(map(int,((coeff@B)%3)@pw)))

# An absorption certificate: if the six-term sums of the twelve doubles
# contain a LINEAR 3-flat K, any 17 of the eighteen W have a 9-subset
# summing into K. Indeed D((F3^7/K) + C9)=17, and the length coordinate
# forces a nonempty zero-sum in the augmented group to have length nine.
# Thus this test does not require distinct W, the cap, or the prescribed total.
rank = {3**j:j for j in range(6)}
by=Counter(); weighted=Counter(); matching=defaultdict(Counter)
openrows=[]; total=0
for r in range(1,6):
    seen=set()
    for R in subspaces(r):
        total+=1
        if R in seen: continue
        ix=np.array(R)
        orbit=set(map(tuple,np.sort(act[:,ix],axis=1).tolist()))
        seen.update(orbit)
        pi=np.min(add[:,ix],axis=1)
        core=pi[D]; distinct=np.unique(core)
        if any(pi[add[a,b]]==pi[neg[c]] for a,b,c in combinations(distinct,3)):
            by[5-r,"noncap"]+=1
            continue
        b=5-r; pts=np.unique(pi); sums=np.unique(pi[six])
        hist=Counter(rank[len(np.unique(pi[l]))] for l in L)
        matching[b][tuple(sorted(hist.items()))]+=1
        assert int(pi[sig])==int(pi[int((v[core].sum(axis=0)%3)@pw)])
        K=None
        if b==3 and len(sums)==27: K=pts
        if b==4:
            for a in v[dirs]:
                if np.any(v[ix]@a%3): continue
                ker=pts[v[pts]@a%3==0]
                assert len(ker)==27
                if np.all(np.isin(ker,sums)):
                    K=ker; break
        label="linear 3-flat" if K is not None else "open"
        if K is not None:
            assert len(K)==27 and set(map(int,pi[add[K[:,None],K]])).issubset(K)
        else:
            mult=tuple(sorted(map(int,np.unique(core,return_counts=True)[1]),reverse=True))
            openrows.append((b,mult,tuple(map(int,core)),tuple(sorted(hist.items())),
                             len(sums),0 in sums,len(orbit)))
        by[b,label]+=1; weighted[b,label]+=len(orbit)
    print("relation dimension",r,"labeled spaces:",len(seen),flush=True)
print("rank and absorption outcome -> affine core types / labeled relation spaces:",
      [(k,n,weighted[k]) for k,n in sorted(by.items()) if k[1]!="noncap"])
print("rank and noncap core orbits:",[(b,n) for (b,s),n in sorted(by.items()) if s=="noncap"])
print("true matching-rank histograms by core rank:",
      {b:dict(c) for b,c in sorted(matching.items())})
print("open types (affine rank, multiplicities, six quotient codes, matching ranks,"
      " six-sum size, contains zero, labeled relation spaces):")
for row in openrows: print(row)
```
