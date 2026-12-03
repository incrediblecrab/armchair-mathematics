```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
import tempfile, pickle, os
import numpy as np
import networkx as nx

# High-side orientation within a class: actual arcs for B, reversed arcs for A.
# Thus each row has light degree ell[x]=3+delta[x]-deg_H(x). Each column
# has degree 2 or 3 because the three A->B arcs must form a matching.
def canon(adj,col):
    def rec(x,p):
        return col[x],tuple(sorted(rec(y,x) for y in adj[x] if y!=p))
    return min(rec(x,-1) for x in range(len(adj)))

species={}
for n in range(1,10):
    for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        adj=tuple(tuple(g[x]) for x in range(n))
        parity=nx.single_source_shortest_path_length(g,0)
        leaves=sum(len(a)==1 for a in adj)
        for flip in range(2):
            A=[x for x in range(n) if parity[x]%2==flip]
            B=[x for x in range(n) if x not in A]
            for i,j in product(range(min(2,len(A))+1),range(min(1,len(B))+1)):
                if n+i+j+leaves>11: continue
                for a,b in product(combinations(A,i),combinations(B,j)):
                    col=tuple((int(x in B),1+int(x in a+b)) for x in range(n))
                    species.setdefault(canon(adj,col),(adj,col,(len(A),len(B),i,j)))
bins=defaultdict(list)
for i,s in enumerate(species.values()): bins[s[2]].append((i,s))
keys=sorted(bins)
goal=(7,8,2,1)

def forests():
    for i,k in enumerate(keys):
        for l in keys[i:]:
            m=tuple(g-x-y for g,x,y in zip(goal,k,l))
            if m<l or m not in bins: continue
            for (p,s),(q,t),(r,u) in product(bins[k],bins[l],bins[m]):
                if (k==l and p>q) or (l==m and q>r): continue
                adj=[]; C=[]; comps=[]
                for a,col,_ in (s,t,u):
                    z=len(C); C.extend(col); comps.append(tuple(range(z,len(C))))
                    adj.extend(tuple(z+y for y in nb) for nb in a)
                lower=[int(len(a)==1) for a in adj]
                for x,nb in enumerate(adj):
                    if len(nb)!=1: continue
                    side,d=C[x]
                    for w in [-1]+[y for y in range(15) if C[y][0]!=side and y!=nb[0]]:
                        slots=3+d-(w!=-1)
                        if sum(y!=x and C[y][0]==side and (not adj[y] or adj[y]==(w,))
                               and 3+C[y][1]-len(adj[y])<=slots for y in range(15))>=d+1: break
                    else: lower[x]=2
                if any(sum(C[x][1]+lower[x] for x in R)>11 for R in comps): continue
                order=sorted(range(15),key=lambda x:(C[x],len(adj[x]),x))
                adj1=tuple(tuple(sorted(order.index(y) for y in adj[x])) for x in order)
                yield adj1,tuple(C[x][1] for x in order),tuple(lower[x] for x in order)

def local(n):
    N=(1<<n)-1
    U=[]; W=[]; S=[]
    for z in range(3):
        for ix in combinations(range(n),z):
            s=sum(1<<j for j in ix); w=N^s
            while True:
                U.append(N^s^w); W.append(w); S.append(s)
                if not w: break
                w=(w-1)&(N^s)
    U,W,S=map(lambda a:np.array(a,dtype=np.int32),(U,W,S))
    # For every row subset X, bound how much row supply it can carry.
    # Columns accept at most 3 units. Any unmet lower bound of 2 units
    # per column after using all admissible X arcs must be supplied by X^c.
    cap=np.empty((1<<n,len(U)),dtype=np.int8)
    for X in range(1<<n):
        upper=np.zeros(len(U),dtype=np.int16); unmet=upper.copy()
        xu=np.array([(int(u)&X).bit_count() for u in U],dtype=np.int16)
        for j in range(n):
            num=X.bit_count()-((X>>j)&1)-((W>>j)&1)*xu
            upper+=np.minimum(3,num).astype(np.int16)
            unmet+=np.maximum(0,2-num).astype(np.int16)
        cap[X]=np.minimum(upper,3*n-3-unmet)
    return U,W,S,cap
aU,aW,aS,aCap=local(7)
bU,bW,bS,bCap=local(8)
# A's local shores are reversed. Retain every global size-two separator.
ia=[]; ib=[]
for z in range(3):
    ai=np.flatnonzero([int(s).bit_count()==z for s in aS])
    bi=np.flatnonzero([int(s).bit_count()==2-z for s in bS])
    ia.append(np.repeat(ai,len(bi))); ib.append(np.tile(bi,len(ai)))
ia=np.concatenate(ia); ib=np.concatenate(ib)
gu=aW[ia]|(bU[ib]<<7); gw=aU[ia]|(bW[ib]<<7)
pop=np.array([i.bit_count() for i in range(32768)],np.int8)
good=(pop[gu]>=2)&(pop[gw]>=2)
ia,ib,gu,gw=(x[good] for x in (ia,ib,gu,gw))
def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
allbits=(1<<len(ia))-1
UB=[bits((gu>>v)&1) for v in range(15)]
WB=[bits((gw>>v)&1) for v in range(15)]
cross={(x,y):UB[x]&WB[y] for x in range(7,15) for y in range(7)}
sizeU=[bits(pop[gu]>=k) for k in range(16)]
sizeW=[bits(pop[gw]>=k) for k in range(16)]

@lru_cache(maxsize=256)
def light(n,degs):
    cap,idx=(aCap,ia) if n==7 else (bCap,ib)
    if min(degs)<1 or sum(degs)!=3*n-3: return 0
    sums=[0]
    for d in degs: sums += [k+d for k in sums]
    possible=(np.array(sums,dtype=np.int8)[:,None]<=cap).all(axis=0)
    return bits(possible[idx])

# Also compute all class skeletons compatible with delta colors and
# available row degrees. Their bidirected edges must not straddle any cut.
def skeletons(n):
    high=tuple(range(5,7)) if n==7 else (7,)
    low=tuple(x for x in range(n) if x not in high)
    for ends in __import__('itertools').permutations(low,len(high)):
        pair=tuple(zip(high,ends))
        rem=tuple(x for x in low if x not in ends)
        for first in combinations(rem,3):
            if n==8 and first[0]!=rem[0]: continue
            second=tuple(x for x in rem if x not in first)
            for c in first:
                for d in second or (None,):
                    yield pair+tuple((c,x) for x in first if x!=c)+tuple((d,x) for x in second if x!=d)
sk={}
for n,U,W,idx in [(7,aU,aW,ia),(8,bU,bW,ib)]:
    sk[n]=[]
    for tree in skeletons(n):
        need=tuple(sum(i in e for e in tree) for i in range(n))
        ok=np.ones(len(U),dtype=bool)
        for x,y in tree:
            ok &= (((U>>x)&(W>>y)|(U>>y)&(W>>x))&1)==0
        sk[n].append((need,np.flatnonzero(ok),tree))
@lru_cache(maxsize=256)
def skeleton_domain(n,degs):
    ok=np.zeros(len(aU if n==7 else bU),dtype=bool)
    for need,ix,_ in sk[n]:
        if all(a<=b for a,b in zip(need,degs)): ok[ix]=True
    return bits(ok[ia if n==7 else ib])

def branch(adj,x,block):
    reached={x}; queue=[x]
    for v in queue:
        for w in adj[v]:
            if w!=block and w not in reached:
                reached.add(w); queue.append(w)
    return reached

# Store survivors compactly; do not store the global cut bitsets.
stages=Counter(); survivors=[]; dmins=Counter(); tiny=None
for adj,delta,lower in forests():
    stages['previous']+=1
    ell=tuple(3+d-len(a) for d,a in zip(delta,adj))
    dom=light(7,ell[:7])&light(8,ell[7:])
    dom &= skeleton_domain(7,ell[:7])&skeleton_domain(8,ell[7:])
    H=[(x,y) for x in range(7,15) for y in adj[x]]
    prefix=[dom]
    for e in H: prefix.append(prefix[-1]&~cross[e])
    post=allbits; sizes=[]
    for j in reversed(range(len(H))):
        x,y=H[j]
        b1=branch(adj,x,y); b2=branch(adj,y,x)
        k1=1+sum(delta[v]+lower[v] for v in b1)
        k2=1+sum(delta[v]+lower[v] for v in b2)
        d=prefix[j]&post&cross[x,y]&sizeU[k1]&sizeW[k2]
        sizes.append(d.bit_count())
        post &= ~cross[x,y]
    if min(sizes)==0: continue
    stages['every heavy arc has a cut domain']+=1
    dmins[min(sizes).bit_length()]+=1
    survivors.append((adj,delta,lower))
    if tiny is None or sum(sizes)<tiny[0]: tiny=(sum(sizes),sizes[::-1],adj)
fd,path=tempfile.mkstemp(prefix="trigadget-forests-",suffix=".pickle")
with os.fdopen(fd,"wb") as f: pickle.dump(survivors,f)
print("q=3,h=12; global partitions",len(gu),"skeletons",len(sk[7]),len(sk[8]))
print("forest counts",dict(stages),"min-domain bit-length histogram",dict(sorted(dmins.items())))
print("smallest domain sum",tiny,"forest artifact",path,flush=True)
```
