```python
from collections import Counter
from functools import cache
from fractions import Fraction
from hashlib import sha256
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
D = 11
layers = [(a,b) for a in range(5) for b in range(5-a)]
caps = np.array([2048,772,352,112,22,772,220,74,18,352,74,14,112,18,22],
                dtype=np.int64)
top = [(j//2,(1<<j)-1,5-j//2) for j in range(12)]

@cache
def L(n,r):
    return sum(comb(n,i) for i in range(r+1))

@cache
def splits(p,q):
    return tuple(2*L(p+2*r,r)*L(q+10-2*r,5-r) for r in range(6))

@cache
def weights(p,q):
    return tuple(comb(p,a)*comb(q,b) for a,b in layers)

@cache
def container(p,q,j):
    if j%2:
        return container(q,p,11-j)
    r = j//2
    t = 5-r
    u,v = p+2*r,q+2*t+1
    # For the exceptional right rank t+1, the two possible EKR bounds
    # multiplied by the size of the layer are already integers.
    return L(u,r)*L(v,t) + sum(
        max((comb(u-1,i-1) if i else 0)*comb(v,t+1),
            comb(u,i)*comb(v-1,t)) for i in range(r+1))

m = np.arange(2048)
pref = np.array([[(s&((1<<j)-1)).bit_count() for j in range(12)]
                 for s in range(2048)],dtype=np.int8)
pop = pref[:,-1]
H = np.zeros((2048,2048),dtype=np.int8)
mn = np.zeros_like(H)
for j in range(1,12):
    z = pref[:,j]
    np.maximum(H,z[:,None]+z-j,out=H)
    np.minimum(mn,z[:,None]-z,out=mn)

V = [(a,int(s),b) for a,b in layers
     for s in m[H.diagonal()>=np.maximum(2*a,2*pop+2*b-11)]]
a,s,b = np.array(V,dtype=np.int16).T
k = pop[s]+b
ell = np.array([layers.index((a,b)) for a,s,b in V])
n = len(V)
ix = np.arange(n)

def conflicts(x,y):
    return H[s[x,None],s[y]] < np.maximum(a[x,None]+a[y],k[x,None]+k[y]-11)

deg = np.empty(n,dtype=int)
for h in range(0,n,96):
    x = ix[h:h+96]
    deg[x] = conflicts(x,ix).sum(axis=1)
order = np.lexsort((ix,s,deg))
V = [V[i] for i in order]
a,s,b,k,ell = [z[order] for z in (a,s,b,k,ell)]

def bits(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")

def pack(z):
    return [int.from_bytes(v.tobytes(),"little")
            for v in np.packbits(z,axis=1,bitorder="little")]

conf,down = [],[]
for h in range(0,n,96):
    x = ix[h:h+96]
    conf.extend(pack(conflicts(x,ix)))
    # i dominates w on both prefix inequalities iff w is in down[i].
    d = mn[s[x,None],s]>=np.maximum(a[x,None]-a,k[x,None]-k)
    assert np.all(d[np.arange(len(x)),x])
    down.extend(pack(d))
full = (1<<n)-1
lb = [bits(ell==i) for i in range(15)]
strength = 2*pref[s].sum(axis=1)-12*(a+k)
domorder = np.argsort(-strength,kind="stable")
blockers = []
bc = [caps]
for x,u,y in top:
    compatible = H[u,s]>=np.maximum(x+a,u.bit_count()+y+k-11)
    bc.append(np.minimum(caps,np.bincount(ell[compatible],minlength=15)))
    outside = bits(~compatible)
    gens = []
    for i in domorder:
        i = int(i)
        if outside>>i&1:
            gens.append(i)
            outside &= ~down[i]
    assert not outside
    blockers.append(gens)
bc = np.stack(bc)

@cache
def first_upper(p,q):
    ex = np.array([0]+[comb(p,x)*comb(q,y) for x,u,y in top],dtype=np.int64)
    v = bc@weights(p,q)+ex
    v[1:][ex[1:]==0] = 0
    return tuple(map(int,v))

rects = Counter()
hard = []
digest = sha256()
def record(*v):
    digest.update((repr(v)+"\n").encode("ascii"))

def rectangles(pl,ph,ql,qh):
    ph,ql = min(ph,qh),max(ql,pl)
    if pl>ph or ql>qh: return
    u = max(first_upper(ph,qh))
    B = max(splits(pl,ql))
    if u<=B:
        rects["leaves"]+=1
        rects["points"]+=sum(qh-max(ql,p)+1 for p in range(pl,ph+1))
        record("R",pl,ph,ql,qh,u,B)
    elif pl==ph and ql==qh:
        hard.append((pl,ql))
    elif ph-pl>=qh-ql:
        mid=(pl+ph)//2
        rectangles(pl,mid,ql,qh)
        rectangles(mid+1,ph,ql,qh)
    else:
        mid=(ql+qh)//2
        rectangles(pl,ph,ql,mid)
        rectangles(pl,ph,mid+1,qh)
rectangles(2,299,2,299)
assert rects["points"]+len(hard)==44551
print("rectangle certificates",dict(rects),"remaining",len(hard),flush=True)

singles = Counter()
single_bad = []
zero = []
for p,q in hard:
    B = max(splits(p,q))
    row = first_upper(p,q)
    if row[0]>B: zero.append((p,q))
    for j in range(12):
        if row[j+1]>B:
            u = container(p,q,j)
            singles[j]+=1
            if u>B: single_bad.append((p,q,j,u,B))
            record("S",p,q,j,u,B)
print("remaining single branches checked by prefix container",sum(singles.values()),
      "by prefix length",sorted(singles.items()),"failures",single_bad[:30],flush=True)

def tie(pq):
    p,q=pq
    h,l=sorted(splits(p,q),reverse=True)[:2]
    return Fraction(h-l,h),q,p
zero.sort(key=tie)
W = np.array([weights(p,q) for p,q in zero],dtype=np.int64)
bench = np.array([max(splits(p,q)) for p,q in zero],dtype=np.int64)
ords = np.argsort(-W,axis=1,kind="stable")
prefix = np.bitwise_or.accumulate(1<<ords,axis=1)
sw = np.take_along_axis(W,ords,axis=1)
delta = sw-np.pad(sw[:,1:],((0,0),(0,1)))
good = sum(1<<j for j in range(12)
           if all(container(p,q,j)<=B for (p,q),B in zip(zero,bench)))
print("zero branches",len(zero),"uniformly usable prefix lengths",
      [j for j in range(12) if good>>j&1],flush=True)

def partition(C, layerorder, cs):
    # Deterministic disjoint conflict classes. Their signatures suffice
    # to bound the number selected from any union of layers.
    hist = np.zeros(32768,dtype=np.int32)
    for h,l in enumerate(layerorder):
        while C&lb[l]:
            avail = C&lb[l]
            e = avail&-avail
            i = e.bit_length()-1
            C ^= e
            avail = C&conf[i]
            sig = 1<<l
            for z in layerorder[h:]:
                v = avail&lb[z]
                if v: sig |= 1<<z
                while v:
                    e=v&-v
                    i=e.bit_length()-1
                    C ^= e
                    avail &= conf[i]
                    v=avail&lb[z]
            hist[sig]+=1
    assert C==0
    cnt=int(hist.sum())
    for i in range(15):
        v=hist.reshape(-1,2,1<<i)
        v[:,1]+=v[:,0]
    rank=cnt-hist[::-1]
    for i in range(15):
        v=rank.reshape(-1,2,1<<i)
        np.minimum(v[:,1],v[:,0]+cs[i],out=v[:,1])
    return rank

def verify_win(C,h):
    p,q=zero[h]
    verts=[V[i] for i in range(n) if C>>i&1 and W[h,ell[i]]>0]
    score=sum(comb(p,x)*comb(q,y) for x,u,y in verts)
    assert score>max(splits(p,q))
    for i,(x,u,y) in enumerate(verts):
        for xx,uu,yy in verts[i:]:
            req=max(x+xx,u.bit_count()+uu.bit_count()+y+yy-11)
            assert any((u&((1<<j)-1)).bit_count()+(uu&((1<<j)-1)).bit_count()-j>=req
                       for j in range(12))
    print("COUNTEREXAMPLE n,p,q",p+q+11,p,q,"weight",score,"splits",splits(p,q),
          "verified pairs with self",len(verts)*(len(verts)+1)//2,
          "trace list (a,mask,b)",verts,flush=True)
    raise SystemExit

stats=Counter()
unfinished=set()
def rec(C,todo,rows):
    if not len(rows): return
    if monotonic()-start>247:
        unfinished.update(map(int,rows))
        return
    stats["nodes"]+=1
    tests=[]
    for j,g in enumerate(blockers):
        if not (todo>>j&1): continue
        gg=[i for i in g if C>>i&1]
        if not gg:
            stats["container leaves"]+=1
            record("T",j,tuple(map(int,rows)))
            return
        if any(not (C&conf[i]) for i in gg):
            todo ^= 1<<j
        else:
            tests.append((len(gg),-min((C&conf[i]).bit_count() for i in gg),j,gg))
    cs=np.minimum(caps,[(C&b).bit_count() for b in lb]).astype(np.int32)
    u=W[rows]@cs
    record("L",tuple(map(int,cs)),len(rows),int((u<=bench[rows]).sum()))
    rows=rows[u>bench[rows]]
    if not len(rows):
        stats["cap leaves"]+=1
        return
    # One partition serves all current parameter pairs, even if they
    # order weights differently. Try a second priority only if needed.
    tried=set()
    for pos in (0,-1):
        lo=tuple(map(int,ords[rows[pos]]))
        if lo in tried: continue
        tried.add(lo)
        rank=partition(C,lo,cs)
        u=(rank[prefix[rows]]*delta[rows]).sum(axis=1)
        record("P",lo,len(rows),int((u<=bench[rows]).sum()),
               sha256(rank.astype("<i4").tobytes()).hexdigest())
        rows=rows[u>bench[rows]]
        stats["partitions"]+=1
        if not len(rows):
            stats["partition leaves"]+=1
            return
    if tests:
        _,_,j,g=min(tests)
        todo &= ~(1<<j)
        g.sort(key=lambda i:-(down[i]&C).bit_count())
        record("A",j,tuple(g))
        for i in g:
            if not (C>>i&1): continue
            rec(C&~conf[i],todo,rows)
            C &= ~down[i]
        # All closed cliques not covered by the include branches
        # are inside the certified j-container.
        stats["implicit container leaves"]+=1
        return
    active=[i for i in range(n) if (C>>i)&1 and C&conf[i]]
    if not active:
        verify_win(C,int(rows[0]))
    i=max(active,key=lambda i:min((C&down[i]).bit_count(),(C&conf[i]).bit_count()))
    stats["binary nodes"]+=1
    record("B",i)
    rec(C&~conf[i],todo,rows)
    rec(C&~down[i],todo,rows)

rec(full,good,np.arange(len(zero)))
print("batched zero-branch certificate counts",dict(stats),
      "unfinished pairs",len(unfinished),"first",[zero[i] for i in sorted(unfinished)[:30]],
      "single failures",len(single_bad),"sha256",digest.hexdigest(),
      "elapsed",round(monotonic()-start,1),flush=True)
```
