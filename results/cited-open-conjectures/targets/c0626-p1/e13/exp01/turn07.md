```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def hist(n, k, bound=18):
    if k == 1:
        if n <= bound:
            yield (n,)
        return
    for a in range(max(0, n-(k-1)*bound), min(n,bound)+1):
        for h in hist(n-a,k-1,bound):
            yield (a,)+h

Y = np.array([(i%3,i//3) for i in range(9)])
Yaff = []
for a,b,c,d in product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for u,w in Y:
            Yaff.append(((Y[:,0]*a+Y[:,1]*b+u)%3
                         +3*((Y[:,0]*c+Y[:,1]*d+w)%3)))
Yaff=np.array(Yaff)
units=32**np.arange(9,dtype=np.int64)
images=units[Yaff]
seen=set(); profiles=[]
for b in range(2,19):
    for h in hist(18-b,8,b):
        p=(b,)+h
        if int(units@p) in seen or np.any((p@Y)%3): continue
        orb=set(map(int,images@p))
        seen.update(orb); profiles.append((p,len(orb)))
assert len(profiles)==613 and len(seen)==173611
halves={}
for n in (7,9):
    hs=np.array(list(hist(n,9)),dtype=np.int16)
    sy=2*(hs@Y)%3
    for y in product(range(3),repeat=2):
        halves[n,y]=hs[np.all(sy==y,axis=1)]
def quotas(p):
    hs=halves[sum(p)//2,tuple((p@Y)%3)]
    return hs[np.all(hs<=p,axis=1)]

# If two disjoint pairs have the SAME actual projective difference d in B,
# their four orientations fill <d>. The residual 14-term balanced sums
# must therefore lie in H_d = (B/<d>) \ image(union of the 15 kernels).
p5=3**np.arange(5)
v=np.arange(243)[:,None]//p5%3
V=np.column_stack((v,-v.sum(axis=1)%3))
U=((V==1).sum(axis=1)==(V==2).sum(axis=1))
assert U.sum()==141
p4=3**np.arange(4)
z=np.arange(81)[:,None]//p4%3
add=((z[:,None]+z[None,:])%3)@p4
sub=((z[:,None]-z[None,:])%3)@p4
roots=[1,4,14,40,121,125]
H=[]
for d in roots:
    i=np.flatnonzero(v[d])[0]
    pi=(np.delete((v-v[:,i,None]*int(v[d,i])*v[d])%3,i,axis=1))@p4
    h=tuple(sorted(set(range(81))-set(map(int,pi[U]))))
    assert all(int(add[x,sub[x,y]]) not in h for x,y in combinations(h,2))
    H.append(h)
print("actual repeated direction representative -> residual hole count:",
      list(zip(roots,map(len,H))),flush=True)

# Does h contain a translate of A1+...+Ak with the specified factor
# cardinalities? Enumerate all factors in one translate of h, normalizing
# each by a point of the factor. No relative positions are assumed.
@lru_cache(None)
def fit(h, sizes):
    if not sizes: return bool(h)
    n,*rest=sizes
    if n>len(h): return False
    if not rest: return True
    hs=set(h); done=set()
    for a in combinations(h,n):
        dif=tuple(sorted(map(int,sub[list(a),a[0]])))
        if dif in done: continue
        done.add(dif)
        er=tuple(x for x in h if all(int(add[x,y]) in hs for y in dif))
        if fit(er,tuple(rest)): return True
    return False
@lru_cache(None)
def dir_mask(sizes):
    return sum((1<<i) for i,h in enumerate(H) if fit(h,sizes))

# Enumerate the actual equality partition of projective differences in
# all size-two cells. The labels are shared across every quota and deletion.
@lru_cache(None)
def partitions(n):
    if n==0: return ((),)
    ans=[]
    for a in partitions(n-1):
        ans.append(a+(1<<(n-1),))
        for i in range(len(a)):
            ans.append(a[:i]+(a[i]|(1<<(n-1)),)+a[i+1:])
    return tuple(ans)

out=Counter(); weights=Counter(); bymax=Counter(); examples=[]
for pp,weight in profiles:
    p=np.array(pp)
    tiny=tuple(map(int,np.flatnonzero(p==2)))
    pos={x:i for i,x in enumerate(tiny)}
    q9=quotas(p)
    rules=set()
    tmax=0
    for j in q9:
        t=int(np.minimum(j,p-j).sum()); tmax=max(tmax,t)
        if t>=6:
            mask=sum(1<<pos[x] for x in tiny if j[x]==1)
            rules.add((mask,t))
    # For t>=6 every avoiding cube has exactly one repeated direction,
    # of multiplicity >=t-3. This direction cannot switch as the pairing
    # changes inside cells. One-edge changes cannot switch it. A two-edge
    # switch could switch it only for t=6, from dd to ee on four points.
    # Those points form a parallelogram: the third pairing has distinct
    # diagonal directions, so no direction reaches multiplicity three.
    # In any cell of size >=3 a matching of s disjoint edges avoiding a
    # fixed direction exists (its forbidden edges form a matching by cap).
    # Thus >=t-3 of the fixed size-two-cell edges have the dominant color.
    rules=sorted(rules,key=lambda r:-r[1])
    residual_cache={}
    @lru_cache(None)
    def possibilities(C):
        cells=[x for x in tiny if C>>pos[x]&1]
        allowed=(1<<len(H))-1
        for a,b in combinations(cells,2):
            if (a,b) not in residual_cache:
                m=p.copy(); m[[a,b]]=0
                residual_cache[a,b]=(m,quotas(m))
            m,js=residual_cache[a,b]
            for j in js:
                factors=[]
                for x in np.flatnonzero((j>0)&(j<m)):
                    n=int(m[x]); s=int(min(j[x],n-j[x]))
                    if n==2:
                        if not (C>>pos[x]&1): factors.append(2)
                    elif s==1:
                        # Each projected point has at most two lifts in a cap.
                        factors.append((n+1)//2)
                    else:
                        # Split the cell cyclically into s nearly equal
                        # groups after sorting identical projected points
                        # consecutively. Each group has distinct images.
                        k,r=divmod(n,s)
                        factors.extend([k]*(s-r)+[k+1]*r)
                allowed &= dir_mask(tuple(sorted(factors,reverse=True)))
                if not allowed: return 0
        return allowed

    survived_dominant=False; ok=False
    for part in partitions(len(tiny)):
        legal=True
        for mask,t in rules:
            counts=[(C&mask).bit_count() for C in part]
            if max(counts,default=0)<t-3 or sum(n>=2 for n in counts)>1:
                legal=False;break
        if not legal: continue
        survived_dominant=True
        if all(possibilities(C) for C in part if C.bit_count()>=2):
            ok=True
            if len(examples)<10:
                examples.append((pp,part,[(C,possibilities(C)) for C in part if C.bit_count()>=2]))
            break
    possibilities.cache_clear()
    label="open" if ok else "residual hole-set test" if survived_dominant else "dominant direction"
    out[label]+=1; weights[label]+=weight; bymax[tmax,label]+=1
print("joint color-partition and all applicable pair-deletion tests:")
print("outcomes (profile orbits, labeled profiles):",
      [(s,out[s],weights[s]) for s in sorted(out)])
print("maximum quota slots / outcome:",sorted(bymax.items()))
print("first open profiles, size-two-cell partition masks, viable direction-type masks:",examples)
```
