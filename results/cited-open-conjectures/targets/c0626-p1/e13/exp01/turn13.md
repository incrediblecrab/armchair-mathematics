```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
import numpy as np

pw = 3**np.arange(5)
v = np.arange(243)[:,None]//pw % 3
V = np.column_stack((v,-v.sum(axis=1)%3))
neg = (-v%3)@pw
add = ((v[:,None]+v[None,:])%3)@pw
dirs = np.flatnonzero(np.arange(243)<neg)
act = (V[:,np.array(list(permutations(range(6))))][:,:,:5]@pw).T
D = np.array([1,3,9,27,81,0])
copies = np.repeat(D,2)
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
subs = {}
for k in (3,6,9,12):
    ix = np.array(list(combinations(range(12),k)))
    subs[k] = ((v[copies[ix]].sum(axis=1)%3)@pw, (1<<ix).sum(axis=1))
assert np.array_equal(np.unique(subs[6][0]),six) and len(U)==141

def subspaces(r):
    for piv in combinations(range(5),r):
        cells=[(i,j) for i,a in enumerate(piv) for j in range(a+1,5) if j not in piv]
        coeff=np.array(list(product(range(3),repeat=r)),dtype=int).reshape(3**r,r)
        for x in product(range(3),repeat=len(cells)):
            B=np.zeros((r,5),dtype=int)
            for i,j in enumerate(piv): B[i,j]=1
            for (i,j),k in zip(cells,x): B[i,j]=k
            yield tuple(sorted(map(int,((coeff@B)%3)@pw)))

# Parts denote sizes of disjoint zero-sum blocks, in units of three.
# Within a block of length >=18 use any 17 points and D(C3^8)=17;
# within one of length >=24 also use any 23 and D(C3^7 + C9)=23.
# In each case the appended coordinate is 1. No older exclusions are used.
@lru_cache(None)
def force(parts):
    assert sum(parts)==10
    sums=1
    for j in parts: sums |= sums<<j
    if sums & (1<<5): return True
    for i,j in enumerate(parts):
        if j<6: continue
        tests=[range(1,6)]
        if j>=8: tests.append((3,6))
        for test in tests:
            if all(force(tuple(sorted(parts[:i]+parts[i+1:]+(a,j-a))))
                   for a in test):
                return True
    return False

def core_blocks(pi):
    zs=[(int(m),k//3) for k,(s,masks) in subs.items() for m in masks[pi[s]==0]]
    @lru_cache(None)
    def pack(used,blocks):
        if blocks and force(tuple(sorted(blocks+(10-sum(blocks),)))):
            return blocks
        for mask,k in zs:
            if not used&mask:
                res=pack(used|mask,tuple(sorted(blocks+(k,))))
                if res: return res
        return ()
    return pack(0,())

rank={3**j:j for j in range(6)}
by=Counter(); weighted=Counter(); matching=defaultdict(Counter)
opens=[]; certs=Counter()
for r in range(1,6):
    seen=set()
    for R in subspaces(r):
        if R in seen: continue
        ix=np.array(R)
        orbit=set(map(tuple,np.sort(act[:,ix],axis=1).tolist()))
        seen.update(orbit)
        pi=np.min(add[:,ix],axis=1)
        core=pi[D]; distinct=np.unique(core)
        b=5-r; pts=np.unique(pi); sums=np.unique(pi[six])
        hist=tuple(sorted(Counter(rank[len(np.unique(pi[l]))] for l in L).items()))
        if any(pi[add[a,b1]]==pi[neg[c]] for a,b1,c in combinations(distinct,3)):
            label="noncap"
        else:
            matching[b][hist]+=1
            K=None
            if b==3 and len(sums)==27: K=pts
            if b==4:
                for a in v[dirs]:
                    if np.any(v[ix]@a%3): continue
                    ker=pts[v[pts]@a%3==0]
                    assert len(ker)==27
                    if np.all(np.isin(ker,sums)):
                        K=ker; break
            if K is not None:
                # Any 17 W projected modulo K, tagged by 1 in C9, have
                # a zero-sum of precisely nine: D(C3^4 + C9)=17.
                assert len(K)==27 and np.all(np.isin(pi[add[K[:,None],K]],K))
                label="linear 3-flat"
            else:
                bs=core_blocks(pi)
                if bs:
                    label="disjoint zero blocks"; certs[b,bs]+=1
                else:
                    label="open"
                    mult=tuple(sorted(map(int,np.unique(core,return_counts=True)[1]),reverse=True))
                    piv=[]
                    for x in R:
                        if not x: continue
                        generated={0}
                        for a in piv: generated.update(add[a,list(generated)].tolist(),
                                                      add[neg[a],list(generated)].tolist())
                        if x not in generated: piv.append(x)
                    assert len(piv)==r
                    opens.append((b,tuple(piv),mult,hist,len(sums),0 in sums,len(orbit)))
        by[b,label]+=1; weighted[b,label]+=len(orbit)
    assert len(seen)==[1,121,1210,1210,121,1][r]
print("rank and outcome -> affine core types / labeled relation spaces:",
      [(k,n,weighted[k]) for k,n in sorted(by.items())])
print("block certificates (rank, core block lengths / 3):", sorted(certs.items()))
print("true matching ranks by cap core rank:",{b:dict(c) for b,c in sorted(matching.items())})
print("open: rank, relation-space basis codes, core multiplicities, matching ranks,"
      " six-sum size, contains zero, orbit size")
for row in opens: print(row)
```
