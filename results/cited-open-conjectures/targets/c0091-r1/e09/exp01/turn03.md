```python
import itertools as I
import collections as C
import time
import numpy as np
import networkx as nx

# Orient a deleted matching as three wires. Closing one tile by the identity
# restores its parent, so every generator here starts with an empty diagonal.
t0=time.monotonic()
E=list(I.permutations(range(4),2))
P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
w=np.array([144,12,1])
act=D[:,tri]@w
rep=np.unique(act.min(axis=0))
orb=np.searchsorted(rep,act.min(axis=0))
mult=np.bincount(orb)
flip=rev[tri]@w
choices=np.array(list(I.product(range(2),repeat=6)),bool)
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,ports):
    n=len(g); N=[tuple(g[v]) for v in range(n)]
    triples=[set(a) for a in N if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<n:
        v=max(set(range(n))-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),
            len(used.intersection(N[v])),sum(len(a&used) for a in triples if v in a),
            len(N[v]),-v))
        before.append(tuple(used.intersection(N[v])))
        used.add(v);o.append(v)
        test.append([tuple(a-{v}) for a in triples if v in a and a<=used])
    c=[-1]*n; ss=set()
    def dfs(i,k):
        if i==n:
            r=[]
            for v in ports:
                a,b=(c[j] for j in N[v])
                lo,hi=sorted((a,b) if a!=b else set(range(4))-{a,c[v]})
                r.append(12*E.index((c[v],lo))+E.index((c[v],hi)))
            ss.add(tuple(r));return
        v=o[i]
        for x in range(min(4,k+1)):
            if any(c[j]==x for j in before[i]):continue
            if any(len({c[a],c[b],x})!=2 for a,b in test[i]):continue
            c[v]=x;dfs(i+1,max(k,x+1))
        c[v]=-1
    dfs(0,0)
    tab=np.zeros(12**5,bool)
    ss=list(ss)
    for i in range(0,len(ss),256):
        s=np.array(ss[i:i+256],np.int32)
        d=np.where(choices[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        u=norm[d[:,:,0,None],d][:,:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    t=tab.reshape((12,)*5)
    z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=t[np.ix_(p,p,p,p,p)]
    return z

h=nx.Graph([(0,1)])
for a,b,c in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(h,[a,c,b])
nx.add_cycle(h,range(9,14))
spokes=[(v,v+5) for v in range(4,9)]
h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)]
s.add_edges_from(joins)
W=list(I.permutations(range(3)))
tot=C.Counter(); periods=C.Counter(); descriptors={}
common=np.ones((len(rep),1728),bool)
individual=[]; seen=set()

def product(rows,Bpacked):
    r=np.zeros((len(rep),Bpacked.shape[1]),np.uint8)
    for i,x in enumerate(rows):
        if x.any():r[i]=np.bitwise_or.reduce(Bpacked[x],axis=0)
    return np.unpackbits(r,axis=1,bitorder="little").view(bool)

for name,parent,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        g=parent.copy();g.remove_edges_from(cut)
        if not nx.is_connected(g):continue
        z=four(g,tuple(e[0] for e in cut)+tuple(e[1] for e in cut))
        for mask in range(8):
            l=tuple(i+3*((mask>>i)&1) for i in range(3))
            r=tuple((i+3)%6 for i in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip]
            rows=A[rep]
            assert not np.diag(A).any()
            # Simultaneously permuting the wires conjugates every power.
            for p in W:
                change=tri[:,p]@w
                common &= A[np.ix_(change[rep],change)]
            tot[name]+=6
            key=np.packbits(rows).tobytes()
            if key in seen:continue
            seen.add(key)
            bp=np.packbits(A,axis=1,bitorder="little")
            past={key:1};diags=[0]
            for length in range(2,17):
                rows=product(rows,bp)
                diag=int(rows[np.arange(len(rep)),rep]@mult)
                diags.append(diag)
                k=np.packbits(rows).tobytes()
                if k in past:
                    periods[(past[k],length-past[k])]+=1
                    break
                past[k]=length
            else:
                periods['not repeated by 16']+=1
            q=(name,cut,mask)
            individual.append((q,diags))
            # Retain exact matrices for a short mixed-word search.
            descriptors[q]=(A[rep].copy(),bp)
print("oriented generators with multiplicity",dict(tot),"distinct before wire conjugacy",len(seen))
print("power first-repeat (preperiod start,period)",dict(periods))
print("non-singleton empty power diagonals",[(q,d) for q,d in individual if 0 in d[1:]][:12])
print("common labelled transitions",int(common.sum(axis=1)@mult))

# Prioritize cycles between sparse generators with the poorest two-tile
# diagonal. For each retained edge test both alternating and uneven runs.
def diag_product(X,B):
    # For query (i,rep[i]), only column rep[i] of B matters.
    col=((B[:,rep//8]>>(rep%8))&1).T
    return int(np.any(X & col,axis=1)@mult)
keys=list(descriptors)
rng=np.random.default_rng(411)
pairs=[]
for i in range(len(keys)):
    for j in sorted(set(map(int,rng.integers(len(keys),size=10)))-{i}):
        a,b=keys[i],keys[j]
        X,_=descriptors[a]; _,B=descriptors[b]
        pairs.append((diag_product(X,B),i,j))
print("sampled ordered adjacencies",len(pairs),"smallest diagonal",min(pairs)[0],flush=True)
words=[(0,1,0,1),(0,0,1,1),(0,1,0,1,1),(0,0,1,0,1,1),
       (0,1,0,1,0,1,0),(0,1,1,0,0,1,0,1,1)]
counts=C.Counter();mins={};failed=[]
for _,i,j in sorted(pairs)[:100]:
    ks=(keys[i],keys[j])
    cache={(0,):descriptors[ks[0]][0]}
    for word in words:
        for t in range(2,len(word)):
            pref=word[:t]
            if pref not in cache:
                cache[pref]=product(cache[pref[:-1]],descriptors[ks[pref[-1]]][1])
        d=diag_product(cache[word[:-1]],descriptors[ks[word[-1]]][1])
        n=len(word);counts[n]+=1;mins[n]=min(mins.get(n,1729),d)
        if d==0:failed.append((ks,word))
print("mixed closure counts by length",dict(counts),"minimum labelled diagonal sizes",mins)
print("four-failing mixed words",len(failed),failed[:5])
print("seconds",round(time.monotonic()-t0,2))
```
