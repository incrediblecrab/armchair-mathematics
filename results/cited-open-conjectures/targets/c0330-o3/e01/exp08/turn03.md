```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

# F: six cyclic independent bags X_i, an independent pendant bag Y_i
# adjacent exactly to X_i, plus t disjoint K2's and arbitrary isolates.
# Allow empty cycle sites. An independent nonisolated bag weighs at most
# 3 in a saturated example: the repaired cross-edge clique gives s
# independent vertices anticomplete to its whole bag, and h=s+3.
# Thus this search needs no assumed upper bound on the pendant weights.
E = [(i,(i+1)%6) for i in range(6)] + [(i,6+i) for i in range(6)]
B = 12
full = (1<<B)-1
nb = [0]*B
for i,j in E:
    nb[i] |= 1<<j
    nb[j] |= 1<<i
out = [full & ~(nb[i]|nb[j]|(1<<i)|(1<<j)) for i,j in E]

# In each profile store the minimum budget needed:
# 0 = independent, 1 = at most one edge, 2 = subgraph of P4 plus isolates.
P = [set() for _ in range(len(E)+1)]
P[0].add((full,0,(),0))
for z in range(2,7):
    for A in combinations(range(B),z):
        mask = sum(1<<i for i in A)
        if any(not (nb[i]&mask) for i in A):
            continue
        rem = full ^ mask
        for i in A:
            rem &= ~nb[i]
        pairs = [(k,A.index(i),A.index(j)) for k,(i,j) in enumerate(E)
                 if i in A and j in A]
        for total in range(z,7):
            for extra in combinations_with_replacement(range(z),total-z):
                w = [1]*z
                for i in extra:
                    w[i] += 1
                if max(w)>3:
                    continue
                ds = [0]*z
                ec = 0
                for _,i,j in pairs:
                    ds[i] += w[j]
                    ds[j] += w[i]
                    ec += w[i]*w[j]
                if ec>4:
                    continue
                req = tuple(zip(A,w))
                if total<=4 and ec<=3 and max(ds)<=2 and (total,ec)!=(3,3):
                    P[0].add((rem,total,req,min(ec,2)))
                for k,i,j in pairs:
                    non = total-int(ds[i]==1)-int(ds[j]==1)
                    if non>4 or (non,ec-1)==(3,3):
                        continue
                    if any(ds[l]-int(l in (i,j) and w[l]==1)>2 for l in range(z)):
                        continue
                    P[1+k].add((rem,total,req,min(ec-1,2)))

class Eval:
    def __init__(self,W):
        self.W = W
        self.ac = {0:np.zeros(len(W),dtype=np.int16)}
        self.pc = {}
    def alpha(self,mask):
        if mask not in self.ac:
            bit = mask & -mask
            i = bit.bit_length()-1
            self.ac[mask] = np.maximum(self.alpha(mask^bit),
                                      self.W[:,i] + self.alpha(mask & ~(bit|nb[i])))
        return self.ac[mask]
    def score(self,k,original=None):
        V = (np.full((3,len(self.W)),-500,dtype=np.int16) if original is None
             else original.copy())
        for rem,total,req,level in P[k]:
            if req not in self.pc:
                ok = np.ones(len(self.W),dtype=bool)
                for i,c in req:
                    ok &= self.W[:,i]>=c
                self.pc[req] = np.where(ok,0,-500).astype(np.int16)
            np.maximum(V[level],self.alpha(rem)+total+self.pc[req],out=V[level])
        return np.maximum.accumulate(V,axis=0)

def with_matching(V,t):
    v = V[2]+t
    if t>=1:
        v = np.maximum(v,V[1]+t+1)
    if t>=2:
        v = np.maximum(v,V[0]+t+2)
    return v

def f(m):
    return m*(m-1)//2 - (m+3*(m%2))//2

@lru_cache(None)
def leaves(pos):
    return np.array(list(product(*(range(4) if x else (0,) for x in pos))),
                    dtype=np.int16)

def canon(x):
    return min(u[i:]+u[:i] for u in (x,x[::-1]) for i in range(6))

def run():
    counts = Counter()
    by_t = Counter()
    rejected = None
    for x in product(range(4),repeat=6):
        if x!=canon(x):
            continue
        Y = leaves(tuple(bool(c) for c in x))
        W = np.column_stack((np.tile(np.array(x,dtype=np.int16),(len(Y),1)),Y))
        n = W.sum(axis=1,dtype=np.int16)
        we = [W[:,i]*W[:,j] for i,j in E]
        ef = sum(we)
        ev = Eval(W)
        # tau<=m-1: delete outside an optimal retained set, then cover
        # its P4 edges by two vertices. Also m>=n-alpha(out[e]) for
        # each present e because a repaired clique contains both endpoints.
        low = n-ev.alpha(full)+1
        for k,r in enumerate(out):
            low = np.maximum(low,np.where(we[k]>0,n-ev.alpha(r),0))
        counts['core weightings'] += len(W)
        # Delta<=9 and |E(F)|<=9*tau<=9*(m-1). Strict density forces
        # m<=19, hence t<=18. Each additional K2 raises low by one.
        pairs = [(t,np.flatnonzero((low+t<=19)&
                                   (ef+t>f(np.maximum(4,low+t)))))
                 for t in range(19)]
        pairs = [(t,ix) for t,ix in pairs if len(ix)]
        if not pairs:
            continue
        union = np.unique(np.concatenate([ix for _,ix in pairs]))
        base = Eval(W[union]).score(0)
        for t,ix in pairs:
            counts['pass bounds'] += len(ix)
            V = base[:,np.searchsorted(union,ix)]
            h = with_matching(V,t)
            m = n[ix]+2*t-h+3
            gap = ef[ix]+t-f(m)
            take = np.flatnonzero((m>=np.maximum(4,low[ix]+t))&(gap>0))
            counts['strict density and clique compatible'] += len(take)
            if not len(take):
                continue
            ix,V,h,m,gap = ix[take],V[:,take],h[take],m[take],gap[take]
            if t:
                # Deleting one of these K2 edges produces two isolates.
                ok = with_matching(V,t-1)+2==h+1
                ix,V,h,m,gap = ix[ok],V[:,ok],h[ok],m[ok],gap[ok]
            counts['survive matching repair'] += len(ix)
            if not len(ix):
                continue
            e2 = Eval(W[ix])
            good = np.ones(len(ix),dtype=bool)
            for k,(u,v) in enumerate(E):
                present = we[k][ix]>0
                if not (good&present).any():
                    continue
                after = with_matching(e2.score(1+k,V),t)
                assert np.all(after<=h+1)
                lose = good&present&(after!=h+1)
                if lose.any():
                    a = int(np.flatnonzero(lose)[0])
                    rec = (int(gap[a]),x,tuple(map(int,Y[ix[a]])),t,
                           int(h[a]),int(m[a]),(u,v),int(after[a]))
                    if rejected is None or rec>rejected:
                        rejected=rec
                good &= ~lose
                if not good.any():
                    break
            by_t[t] += good.sum()
            if good.any():
                a = int(np.flatnonzero(good)[0])
                pad = max(0,7-int(h[a]))
                print("WIN: X,Y,t,isolates",x,Y[ix[a]].tolist(),t,pad,
                      "n,s,m,h,ef,gap",int(n[ix[a]])+2*t+pad,int(h[a])+pad-3,
                      int(m[a]),int(h[a])+pad,int(ef[ix[a]])+t,int(gap[a]),
                      flush=True)
                return
    print("C6 with pendant bags, optional empty sites and matching:",
          dict(counts),"strict saturated",sum(by_t.values()))
    print("largest recorded failed gap, X,Y,t,h,m,edge,h_after:",rejected)

run()
```
