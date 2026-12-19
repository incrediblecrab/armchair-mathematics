```python
from itertools import product, combinations
from functools import cache
from collections import Counter
from hashlib import sha256
from math import gcd

# Standalone: no path or module from an earlier run is needed.
@cache
def runs(mask,n):
    ends=[i+1 for i in range(n-1) if mask>>i&1]+[n]
    return tuple(y-x for x,y in zip([0]+ends,ends))
@cache
def cost(mask,n):
    return sum(k*(k-1)//2 for k in runs(mask,n))
@cache
def corners(a):
    return tuple(p for p in range(7) if a>>p&1)
def shifted(a,p,unit):
    v=a>>1
    if p<6: v|=1<<p
    if p and unit: v&=~(1<<(p-1))
    return v
@cache
def dim0(a,b,c,p,u):
    return max(0,15-cost(shifted(a,p,u),7)-cost(b>>1,7)-cost(c>>1,7))

# Transpose the three Schubert partitions for a parent size-six Horn
# inequality. The two omitted indices i<j give shape (6-i,7-j).
def pairhorn(X,Y,Z):
    if any(len(set(S))!=2 for S in (X,Y,Z)): return False
    (a,b),(c,d),(e,f)=[(6-min(S),7-max(S)) for S in (X,Y,Z)]
    k=f-b-d
    return e==a+c-k and 0<=k<=min(a-b,c-d)

ties=tuple((x,y,x+y-7) for x in range(1,8) for y in range(8-x,8))
pairproof={}
for u,v in combinations(ties,2):
    if u[1]==v[1] or u[2]==v[2]: continue
    for s,t in ((u,v),(v,u)):
        h=tuple(tuple(sorted(S)) for S in
                ((s[0]-1,t[0]),(s[1],t[1]),(s[2],t[2])))
        if pairhorn(*h):
            pairproof[u,v]=(s[0],h)
            break
    assert (u,v) in pairproof,(u,v)
print("certified incompatible pairs, including repeated x",len(pairproof),
      sha256(repr(sorted(pairproof.items())).encode()).hexdigest(),flush=True)

@cache
def opts(p,b,c):
    return tuple(t for t in ties if t[0]==p+1 and
                 (t[1]==7 or b>>t[1]&1) and c>>(t[2]-1)&1)

@cache
def delete(m,i):
    v=tuple(j for j,k in enumerate(runs(m,7)) for _ in range(k))
    w=v[:i]+v[i+1:]
    return sum(1<<j for j in range(5) if w[j]!=w[j+1]),v.count(v[i])==1

@cache
def tiedcheap(a,b,c,p,y,z,u):
    # A sole tight tail facet deletes one row on each side. If any
    # deleted part was a singleton, projection of the affine hull
    # onto the child leaves only its trace and its plateau equations.
    # A forced proper child Horn equality would then select the same
    # nontrivial fraction of every block on all three sides.
    data=[delete(m,i) for m,i in ((shifted(a,p,u),p),(b>>1,y-1),(c>>1,z-1))]
    masks=[v for v,s in data]
    if any(s for v,s in data) and gcd(*(k for m in masks for k in runs(m,6)))==1:
        return max(0,10-sum(cost(m,6) for m in masks))
    return 0

def main():
    good=[m for m in range(128) if cost(m,8)<=9]
    hist=Counter(); cheap=Counter(); active=Counter(); examples={}
    for a in good:
        ps=corners(a)
        if len(ps)>3: continue
        for b in good:
            if not b&1 or (a&1 and (b.bit_count()>3 or a>b)): continue
            for c in good:
                if cost(a,8)+cost(b,8)+cost(c,8)>13: continue
                ds=[dim0(a,b,c,p,True) for p in ps]
                seen=surv=False
                for pat in product(*[(None,)+opts(p,b,c) for p in ps]):
                    if sum(1 if t else min(4,d+1) for t,d in zip(pat,ds))>3: continue
                    ts=[t for t in pat if t]
                    if any(tuple(sorted((u,v))) in pairproof for u,v in combinations(ts,2)): continue
                    if len(ts)>=2:
                        u,v=ts[:2]
                        if u[1]==v[1]:
                            y=u[1]
                            assert all(t[1]==y for t in ts)
                            assert pairhorn((u[0],v[0]),(y-1,y),(u[2],v[2]))
                            if b>>(y-1)&1: continue
                        else:
                            z=u[2]
                            assert z<7 and all(t[2]==z for t in ts)
                            assert pairhorn((u[0],v[0]),(u[1],v[1]),(z,z+1))
                            if c>>z&1: continue
                    typ="single" if len(ts)==1 else "same y" if ts[0][1]==ts[1][1] else "same z"
                    key=(len(ps),len(ts),typ)
                    hist[key]+=1; seen=True
                    lb=0
                    for p,t in zip(ps,pat):
                        us=(True,False) if p else (False,)
                        d=min((tiedcheap(a,b,c,p,t[1],t[2],u) if t else dim0(a,b,c,p,u)) for u in us)
                        lb+=min(4,d+1)
                    if lb<=3:
                        cheap[key]+=1; surv=True
                        examples.setdefault(key,(a,b,c,pat,lb))
                active[seen,surv]+=1
    print("support counts (pair-compatible, survives cheap child dimension)",sorted(active.items()))
    print("pair-compatible assignments",sorted(hist.items()))
    print("remaining assignments after child dimension",sorted(cheap.items()))
    print("sample remaining assignments",sorted(examples.items()))
main()
```
