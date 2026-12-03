```python
from collections import Counter
import networkx as nx
import numpy as np

# Test all k=4 heavy forests, with arbitrary shores (a relaxation of
# cyclic intervals). Exploit the fact that different pure witnesses
# can force the SAME five low neighbors before a matching is chosen.
s, k, F = 10, 4, 1023
pc = np.array([x.bit_count() for x in range(1024)], dtype=np.int16)
trees = [[] for _ in range(17)]

def rooted(G,x,p):
    return tuple(sorted(rooted(G,y,x) for y in G[x] if y!=p))

for n in range(1,17):
    for G in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        if max(dict(G.degree()).values())>5: continue
        dist=nx.single_source_shortest_path_length(G,0)
        A=[i for i in G if not dist[i]%2]
        B=[i for i in G if dist[i]%2]
        if max(len(A),len(B))>10: continue
        def matching(x,p):
            ch=[matching(i,x) for i in G[x] if i!=p]
            base=sum(v for v,f in ch)
            return base+int(any(v==f for v,f in ch)),base
        nu=matching(0,-1)[0]
        orientations=[(A,B),(B,A)]
        if len(A)==len(B):
            cen=nx.center(G)
            if len(cen)==2 and rooted(G,*cen)==rooted(G,*cen[::-1]):
                orientations.pop()
        for a,b in orientations:
            h=tuple(sum(1<<j for j,y in enumerate(b) if y in G[x]) for x in a)
            t=tuple(sum(1<<i for i,x in enumerate(a) if x in G[y]) for y in b)
            trees[n].append((h,t,nu))

def sizes(n,c,lo):
    if not c:
        if not n: yield ()
        return
    for z in range(lo,n//c+1):
        for rest in sizes(n-z,c-1,z): yield (z,)+rest

def gen(sz,p=0,lo=0,H=(),T=(),nu=0):
    if p==5:
        if len(H)==len(T)==10: yield H,T,nu
        return
    z=sz[p]
    for j in range(lo,len(trees[z])):
        h,t,m=trees[z][j]
        if len(H)+len(h)>10 or len(T)+len(t)>10: continue
        yield from gen(sz,p+1,j if p+1<5 and sz[p+1]==z else 0,
                       H+tuple(x<<len(T) for x in h),
                       T+tuple(x<<len(H) for x in t),nu+m)

def screen(H):
    n=len(H)
    nb=np.zeros((n,1024),np.int16)
    twice=np.zeros_like(nb); ds=np.zeros_like(nb)
    mind=np.full_like(nb,6)
    for i in range(10):
        p=1<<i; r=H[:,i,None]; old=nb[:,:p]
        nb[:,p:2*p]=old|r
        twice[:,p:2*p]=twice[:,:p]|(old&r)
        ds[:,p:2*p]=ds[:,:p]+pc[r]
        mind[:,p:2*p]=np.minimum(mind[:,:p],pc[r])
    v=pc[nb]; deficit=pc[None,:]-v
    mx=deficit.copy()
    for i in range(10):
        t=mx.reshape(n,-1,2,1<<i)
        np.maximum(t[:,:,0],t[:,:,1],out=t[:,:,1])
    z=4+deficit
    private=nb^twice
    h,x=np.nonzero((private!=0)&(v<=4)&(z<=10)&(z>=6-mind)&(mx==deficit))
    X=x.astype(np.int16)
    U=pc[x]; V=v[h,x]; Z=z[h,x]; B=10-Z
    ext=np.zeros(len(x),np.int16)
    marks=np.zeros_like(ext); good=np.ones(len(x),bool)
    for i in range(10):
        inside=(X>>i&1)!=0
        ext+=(~inside)*np.minimum(B,6-pc[H[h,i]])
        d=pc[H[h,i]&private[h,x]]
        marks|=((inside&(d==1)).astype(np.int16)<<i)
        good &= ~inside|(d<=1)
    covered=np.maximum(np.where(B>0,V,0),5*B-ext)
    covered=np.maximum(covered,4-Z)
    missed=np.minimum(np.minimum(5-covered,5*Z-6*U+ds[h,x]),Z+1)
    good &= (missed>=0)&(marks!=0)
    h,X,Z,marks,missed=[a[good] for a in (h,X,Z,marks,missed)]
    # 'common' lies in EVERY possible pure shore with its marked row
    # removed. 'wide' records the possibility of a low neighborhood !=5.
    common=np.full(n,F,np.int16); wide=np.zeros(n,bool)
    support=np.zeros(n,np.int16)
    np.bitwise_and.at(common,h,X^marks)
    np.bitwise_or.at(support,h,marks)
    wide[h[Z!=5]]=True
    best=np.zeros((n,10),np.int16)
    for i in range(10):
        take=(marks>>i&1)!=0
        np.maximum.at(best[:,i],h[take],missed[take])
    out=[]
    for j in range(n):
        S=int(support[j]); K=int(common[j]); bound=0; force=0
        if S and K and not wide[j]:
            # Find all inclusion-minimal Hall-deficient subsets of K.
            # Their HH-neighbor columns all have at least two neighbors
            # in the subset (otherwise subtract the unique neighbor).
            circuits=[]
            y=K
            while y:
                if deficit[j,y]>0: circuits.append(y)
                y=(y-1)&K
            minimal=[]
            for y in sorted(circuits,key=int.bit_count):
                if not any((y&c)==c for c in minimal): minimal.append(y)
            leaves=0
            for y in minimal:
                local=0
                for i in range(10):
                    if y>>i&1 and int(H[j,i]).bit_count()==1: local|=1<<i
                assert local.bit_count()>=2
                leaves|=local
            if leaves:
                # A kernel leaf uses all five low slots L. Every pure
                # shore therefore has the same L. In a mixed rectangle
                # I x J, I_high is exactly the complement of the high
                # neighbors of J_low (both low-subset expansion bounds
                # are tight). If a leaf is in I, J_low avoids L, so ALL
                # of its circuit is in I: its HH edge cannot be private.
                # Nor is this leaf ever marked in a row-pure shore. Its
                # HH edge must therefore have a COLUMN-pure witness.
                bound=K.bit_count()
                for i in range(10):
                    if leaves>>i&1:
                        c=int(H[j,i])
                        if force&c:
                            force=-1; break
                        force|=c
        w=sorted((int(best[j,i]) for i in range(10) if S>>i&1),reverse=True)
        out.append((S,bound,force,tuple(w)))
    return out

def budgets(rec,opp):
    S,b,force,w=rec
    # At most one arrow can be marked at a given pure-side copy: two
    # tight pure shores sharing it have tight intersection; removing it
    # would lose two private neighbors. A singleton high copy is not tight.
    res=[(0,0,0)]
    if force<0 or (force & ~opp[0]): return res
    total=0
    for p,weight in enumerate(w,1):
        total+=weight
        if b:
            # Their union is tight by intersecting tight-set uncrossing;
            # it has u >= b+p high rows, all matched into L, hence u<=5.
            # It has u-1 HH neighbors, thus at most 2u-2 HH entries.
            # Its >=4u+2 residual entries fit in the 25 slots of L only
            # after subtracting every LL entry in L. Exactly these LL
            # entries are missed by EACH of the p row-pure witnesses.
            if b+p>5: break
            cap=min(total,p*(23-4*(b+p)))
        else:
            cap=total
        res.append((p,cap,force.bit_count()))
    return res

hist=Counter()
rank9=Counter()
def batch(records):
    H,T,nu=zip(*records)
    A=screen(np.array(H,np.int16)); B=screen(np.array(T,np.int16))
    for a,b,m in zip(A,B,nu):
        poss=[(p+q,ma+mb) for p,ma,needq in budgets(a,b)
              for q,mb,needp in budgets(b,a) if p>=needp and q>=needq]
        # Five disjoint LL entries need >=3 pure edges and >=15 total
        # misses. A repeated row is in EVERY mixed row shore, so mixed
        # heads are distinct and avoid its three high neighbors: <=7.
        # With both repeats, no mixed independent LL cover is possible.
        passed=tuple(any(p>=t and w>=u for p,w in poss)
                     for t,u in ((3,15),(8,13),(15,11)))
        hist[m,passed]+=1
        if m==9:
            typ=lambda a: ('none' if not a[0] else ('kernel' if a[1] else 'unclassified'))
            rank9[tuple(sorted((typ(a),typ(b))))]+=1

buf=[]
for sz in sizes(20,5,1):
    for rec in gen(sz):
        buf.append(rec)
        if len(buf)==128: batch(buf); buf=[]
if buf: batch(buf)
print("nu: total HH forests; remaining for disjoint LL / one repeat / two repeats")
for m in sorted(set(m for m,p in hist)):
    h=[(p,v) for (j,p),v in hist.items() if j==m]
    print(m,sum(v for p,v in h),*[sum(v for p,v in h if p[i]) for i in range(3)])
print("rank-nine kernel classification, unordered sides:",dict(rank9))
assert sum(hist.values())==106663
assert not any(m>=9 and any(p) and v for (m,p),v in hist.items())

# Independent minimality check on the three-interval k=4 filling from
# the first direct planting. Record ALL critical heavy arcs, not just
# the planted ones, and an exact bypass certificate for a removable arc.
from itertools import combinations
M=[491521,983042,884740,61448,658448,31744,555008,1015808,161792,48128,
   1127,1944,1944,14626,17304,49349,65639,196707,263064,787044]
p=[16,18,19,12,17,11,14,15,13,10,2,4,8,1,7,0,5,6,3,9]
A=[sum(1<<j for j in range(20) if i!=j and M[i]>>p[j]&1) for i in range(20)]
G=nx.DiGraph()
G.add_nodes_from(range(20))
G.add_edges_from((i,j) for i in range(20) for j in range(20) if A[i]>>j&1)
critical={}; first=None
for r,v in list(G.edges):
    if G.out_degree(r)==4 or G.in_degree(v)==4: continue
    G.remove_edge(r,v)
    for S in combinations(set(range(20))-{r,v},3):
        U=1<<r; todo=U; delmask=sum(1<<i for i in S)
        while todo:
            b=todo&-todo; todo^=b
            nb=A[b.bit_length()-1] & ~(U|delmask)
            if b==1<<r: nb &= ~(1<<v)
            U|=nb; todo|=nb
        if not U>>v&1:
            critical[r,v]=(U,delmask); break
    else:
        if first is None:
            paths=list(nx.node_disjoint_paths(G,r,v))[:4]
            assert len(paths)==4
            first=(r,v,paths)
    G.add_edge(r,v)
print("verified heavy arcs, contracted vertex numbering: critical",critical,
      "first removable with bypasses",first)
```
