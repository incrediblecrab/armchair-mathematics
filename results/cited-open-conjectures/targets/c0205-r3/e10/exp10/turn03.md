```python
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache
import networkx as nx
import numpy as np

# Unrestricted k=4 HH forests.  Screen pure witnesses on arbitrary subsets,
# a relaxation of cyclic intervals.  Count LL edges not covered by either
# endpoint's membership in the witness shores.
k, g, side = 4, 5, 10
pc = np.array([i.bit_count() for i in range(1024)], dtype=np.int16)
masks = np.arange(1024)
trees = [[] for _ in range(17)]

def rooted(G,x,p):
    return tuple(sorted(rooted(G,y,x) for y in G[x] if y!=p))

for s in range(1,17):
    for G in ([nx.empty_graph(1)] if s==1 else nx.nonisomorphic_trees(s)):
        if max(dict(G.degree()).values())>5:
            continue
        lev=nx.single_source_shortest_path_length(G,0)
        a=[x for x in G if not lev[x]%2]
        b=[x for x in G if lev[x]%2]
        if max(len(a),len(b))>10:
            continue
        def match(x,p):
            ch=[match(y,x) for y in G[x] if y!=p]
            base=sum(o for o,f in ch)
            return base+int(any(o==f for o,f in ch)),base
        nu=match(0,-1)[0]
        orient=[(a,b),(b,a)]
        if len(a)==len(b):
            cen=nx.center(G)
            if len(cen)==2 and rooted(G,*cen)==rooted(G,*cen[::-1]):
                orient.pop()
        for a,b in orient:
            H=tuple(sum(1<<j for j,y in enumerate(b) if y in G[x]) for x in a)
            K=tuple(sum(1<<i for i,x in enumerate(a) if x in G[y]) for y in b)
            trees[s].append((len(a),len(b),nu,H,K))

def seq(n,c,lo):
    if not c:
        if not n: yield ()
        return
    for s in range(lo,n//c+1):
        for t in seq(n-s,c-1,s):
            yield (s,)+t

def forests(sizes, p=0, lo=0, a=0,b=0,nu=0,H=(),K=()):
    if p==5:
        if a==b==10:
            yield H,K,nu
        return
    s=sizes[p]
    for j in range(lo,len(trees[s])):
        da,db,dm,T,U=trees[s][j]
        if a+da>10 or b+db>10: continue
        yield from forests(sizes,p+1,j if p+1<5 and sizes[p+1]==s else 0,
                           a+da,b+db,nu+dm,H+tuple(x<<b for x in T),
                           K+tuple(x<<a for x in U))

def pure_capacity(H):
    # For pure row shore X let u=|X|, v=|N_HH(X)|, z=u+4-v
    # low neighbors. The unequal matching implies z>=u, hence v<=4.
    # Expansion of every nonempty Y subset X implies
    # |Y|-|N_HH(Y)| <= |X|-|N_HH(X)| (there are only z low neighbors).
    nb=np.zeros((len(H),1024),np.int16)
    twice=np.zeros_like(nb)
    degsum=np.zeros_like(nb)
    mind=np.full_like(nb,6)
    maxdef=np.zeros_like(nb)
    for i in range(10):
        p=1<<i
        old=nb[:,:p]
        row=H[:,i,None]
        nb[:,p:2*p]=old|row
        twice[:,p:2*p]=twice[:,:p]|(old&row)
        degsum[:,p:2*p]=degsum[:,:p]+pc[row]
        mind[:,p:2*p]=np.minimum(mind[:,:p],pc[row])
    v=pc[nb]
    deficit=pc[None,:]-v
    maxdef[:]=deficit
    for i in range(10):
        t=maxdef.reshape(len(H),-1,2,1<<i)
        np.maximum(t[:,:,0],t[:,:,1],out=t[:,:,1])
    z=deficit+4
    private=nb^twice
    possible=((private!=0)&(v<=4)&(z<=10)&(z>=6-mind)&(maxdef==deficit))
    h,x=np.nonzero(possible)
    best=np.zeros((len(H),10),np.int16)
    countable=np.zeros_like(best)
    if not len(x): return best.sum(1),countable.sum(1)
    u=pc[x]; V=v[h,x]; Z=z[h,x]; B=10-Z
    # The 10-Z low columns in the dual shore must have at least V
    # LL neighbors when B>0 (apply expansion just to those low columns).
    # All HH-neighbor columns used by X and no others count toward V.
    # Also account for the actual capacity of the high rows outside X,
    # and the capacity of the Z columns receiving all low entries from X.
    ext=np.zeros(len(x),np.int16)
    for i in range(10):
        ext+=((x>>i&1)==0)*np.minimum(B,6-pc[H[h,i]])
    covered=np.maximum(np.where(B>0,V,0),5*B-ext)
    # A size-four LL matching guarantees at least 4-Z covered edges.
    covered=np.maximum(covered,4-Z)
    missed=np.minimum(5-covered,5*Z-(6*u-degsum[h,x]))
    missed=np.minimum(missed, Z+1)  # all but one LL edge form a matching
    # If any row contributes two private HH neighbors to X, deleting
    # the row violates expansion on X minus that row.
    good=missed>=0
    for i in range(10):
        priv=H[h,i]&private[h,x]
        good &= ((x>>i&1)==0)|(pc[priv]<=1)
    for i in range(10):
        take=good&((x>>i&1)!=0)&((H[h,i]&private[h,x])!=0)
        np.maximum.at(best[:,i],h[take],missed[take])
        countable[h[take],i]=1
    # All tight pure shores containing the same row have tight intersection:
    # their union has at most 10 rows and the intersection contains the row.
    # Thus distinct HH edges at that row cannot both be private in such
    # shores: their intersection would lose two columns on deleting the row.
    return best.sum(1),countable.sum(1)

hist=Counter()
def batch(L):
    H,K,nu=zip(*L)
    va,ca=pure_capacity(np.array(H,dtype=np.int16))
    vb,cb=pure_capacity(np.array(K,dtype=np.int16))
    for m,w,c in zip(nu,va+vb,ca+cb):
        hist[m,int(w),int(c)]+=1

buf=[]
for sizes in seq(20,5,1):
    for rec in forests(sizes):
        buf.append(rec)
        if len(buf)==128:
            batch(buf)
            buf=[]
if buf: batch(buf)
print("nu: total, pass necessary pure count>=3, then also pass summed missing-LL thresholds 11/13/15")
for m in sorted({m for m,w,c in hist}):
    h={(w,c):v for (j,w,c),v in hist.items() if j==m}
    print(m,sum(h.values()),sum(v for (w,c),v in h.items() if c>=3),
          [sum(v for (w,c),v in h.items() if c>=3 and w>=t) for t in (11,13,15)])
# Per LL edge ab at most (5+d_LL(a))+(5+d_LL(b)) of 15 heavy
# witnesses are covered (head budget + tail budget). Summed over the
# five LL edges this requires 11,13,15 misses respectively for LL shapes
# with two, one, or zero repeated endpoints. A mixed witness has no misses.
assert sum(hist.values())==106663
```


