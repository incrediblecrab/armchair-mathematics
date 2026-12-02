```python
import collections as C
import functools as ft
import hashlib
import itertools as I
import time
import networkx as nx
import numpy as np

start = time.monotonic()
F = 16383
def bits(m):
    return [i for i in range(m.bit_length()) if (m >> i) & 1]

# Independent forest generator: graph atlas up to order 7; at order 8
# the leaf bound allows only the path. Rooted colored-tree codes remove
# isomorphisms, with no identification of the two colors.
def forest_list():
    gs = [g for g in nx.graph_atlas_g() if len(g) and nx.is_tree(g)]
    gs.append(nx.path_graph(8))
    def code(g, c, u, p):
        return str(c[u])+"("+''.join(sorted(code(g,c,v,u) for v in g[u] if v!=p))+")"
    ts = {}
    for g in gs:
        deg = [d for _, d in g.degree()]
        if max(deg)>4 or len(g)-1+deg.count(1)>9: continue
        col = nx.bipartite.color(g)
        for flip in range(2):
            c = {u:b^flip for u,b in col.items()}
            key = min(code(g,c,u,-1) for u in g)
            if key in ts: continue
            U = sorted(u for u in g if c[u])
            V = sorted(u for u in g if not c[u])
            ts[key] = (len(g),len(V),tuple(sum(1<<j for j,v in enumerate(V) if g.has_edge(u,v)) for u in U))
    for ks in I.combinations_with_replacement(sorted(ts),3):
        t = [ts[k] for k in ks]
        if sum(n for n,v,r in t)!=14 or sum(v for n,v,r in t)!=7: continue
        rows=[]; off=0
        for n,v,r in t:
            rows.extend(z<<off for z in r); off+=v
        H=tuple((u+7,j) for u,r in enumerate(rows) for j in bits(r))
        assert len(rows)==7 and len(H)==11
        yield tuple(sorted(n for n,v,r in t)), H

ls=[]; ss=[]
for u,v in I.combinations(range(14),2):
    s=1<<u|1<<v; f=F^s; l=f
    while l:
        if 2<=l.bit_count()<=10: ls.append(l); ss.append(s)
        l=(l-1)&f
L=np.array(ls,np.int32); S=np.array(ss,np.int32); R=F^L^S; del ls,ss
pc=np.array([i.bit_count() for i in range(16384)],np.int16)
A=L&127; B=R>>7; Q=S&127; T=S>>7
MX=(A!=0)&(B!=0); IX=A+128*Q; IY=B+128*T; size=pc[L]
cross={(u,v): ((L>>u)&(R>>v)&1).astype(bool) for u in range(7,14) for v in range(7)}
sub=np.arange(128,dtype=np.int16)
mem=((sub[:,None]>>np.arange(7))&1).astype(np.int16)
prof=np.array([p for p in I.product(range(3),repeat=7) if sum(p)==4 and p.count(0)<=4],np.int16)
prid={tuple(p):i for i,p in enumerate(prof)}
rowtot=(3-prof)@mem.T
def hall(d,p,q):
    # For every subset of rows, its demand must fit its column capacity
    # after forbidding the diagonal and P->complement(P+Q).
    t=127^p^q
    pred=np.array([(127^(1<<j)) & (127^p if t>>j&1 else 127) for j in range(7)])
    cap=np.minimum(d,pc[sub[:,None]&pred]).sum(axis=1)
    return (rowtot<=cap).all(axis=1)
@ft.lru_cache(None)
def lower_sorted(d):
    ans=np.full(16384,99,np.int16)
    for p in range(128):
        amt=prof@mem[p]
        for q in range(128):
            if p&q or q.bit_count()>2: continue
            ok=hall(d,p,q)
            if p: ok &= amt>=3-q.bit_count()
            if ok.any(): ans[p+128*q]=amt[ok].min()
    return ans
@ft.lru_cache(None)
def lower(d):
    order=sorted(range(7),key=lambda j:d[j])
    perm=(mem[:,order]@(1<<np.arange(7))).astype(np.int32)
    return lower_sorted(tuple(sorted(d)))[(128*perm[:,None]+perm[None,:]).ravel()]
def groups(H):
    return [[i for i,e in enumerate(H) if w in e] for w in range(14)]
def domains(H):
    g=groups(H); lo=[2]*11; hi=[10]*11
    while True:
        old=lo[:],hi[:]
        for w,es in enumerate(g):
            cap=9-(len(es)==1)
            for i in es:
                if w<7: hi[i]=min(hi[i],1+cap-sum(lo[j]-1 for j in es if i!=j))
                else: lo[i]=max(lo[i],11-cap+sum(11-hi[j] for j in es if i!=j))
        if old==(lo,hi): break
        if any(a>b for a,b in zip(lo,hi)): return [np.empty(0,np.int32)]*11
    dx=tuple(4-len(z) for z in g[:7]); dy=tuple(4-len(z) for z in g[7:])
    x=lower(dx)[IX]; y=lower(dy)[IY]
    ok=(x+y<=4) & (~MX | ((x==3-pc[Q])&(y==3-pc[T])&(x<=7-pc[B])&(y<=7-pc[A])))
    for j in range(7):
        if not dx[j]: ok &= ~MX | ((Q>>j&1)==0)
        if not dy[j]: ok &= ~MX | ((T>>j&1)==0)
    ok &= sum(cross[e].astype(np.int8) for e in H)==1
    return [np.flatnonzero(ok&cross[e]&(size>=lo[i])&(size<=hi[i])) for i,e in enumerate(H)]

@ft.lru_cache(None)
def disj(n):
    aa=[]; bb=[]
    for a in range(1<<n):
        f=((1<<n)-1)^a; b=f
        while True:
            aa.append(a); bb.append(b)
            if not b: break
            b=(b-1)&f
    a=np.array(aa,np.int16); b=np.array(bb,np.int16)
    return a,b,a|b
def pack(H,ds):
    if any(not len(d) for d in ds): return None
    ds=ds[:]; stars=[]
    for w,es in enumerate(groups(H)):
        if len(es)<2: continue
        free=sorted(set(range(14))-{j for i in es for j in H[i]})
        n=len(free); m=np.arange(16384,dtype=np.int32)
        proj=sum((((m>>v)&1)<<i) for i,v in enumerate(free)).astype(np.int16)
        own=sum(1<<i for i,v in enumerate(free) if (v<7)==(w<7))
        stars.append((es,L if w<7 else R,n,proj,pc[np.arange(1<<n)&own],2+len(es)))
    while True:
        change=False
        for es,shore,n,proj,cost,cap in stars:
            masks=[proj[shore[ds[i]]] for i in es]
            tabs=[]
            for z in masks:
                tab=np.zeros(1<<n,bool); tab[z]=True; tabs.append(tab)
            for k,i in enumerate(es):
                rest=[v for j,v in enumerate(tabs) if j!=k]
                tab=rest[0]
                for v in rest[1:]:
                    a,b,u=disj(n)
                    res=np.zeros_like(tab); res[u[tab[a]&v[b]]]=True; tab=res
                mn=np.where(tab,cost,99).astype(np.int16)
                for j in range(n):
                    h=1<<j; tmp=mn.reshape(-1,2*h)
                    np.minimum(tmp[:,h:],tmp[:,:h],out=tmp[:,h:])
                keep=cost[masks[k]]+mn[((1<<n)-1)^masks[k]]<=cap
                if not keep.any(): return None
                if not keep.all(): ds[i]=ds[i][keep]; change=True
        if not change: return ds

left=[]; stats=C.Counter()
for ords,H in forest_list():
    ds=domains(H)
    pure=pack(H,[z[~MX[z]] for z in ds])
    anycut=pack(H,ds)
    stats['forests']+=1
    stats['pure survivors']+=pure is not None
    if anycut is not None and any(MX[z].any() for z in anycut):
        left.append((ords,H,anycut))
print("atlas enumeration",dict(stats),"mixed survivors",len(left),flush=True)

# Enumerate the interfaces literally; the forest is fixed, so do not
# quotient by independent permutations of its vertices.
ints=[]
for e in I.combinations(range(49),4):
    if any(len({v//7 for v in a})==len({v%7 for v in a})==3 for a in I.combinations(e,3)):
        ints.append(e)
E=np.array(ints,np.int16); ex=E//7; ey=E%7; N=len(E)
idxy=[]; ext=[]
for fr,to in ((ex,ey),(ey,ex)):
    h=np.stack([(fr==j).sum(axis=1) for j in range(7)],axis=1)
    idxy.append(np.fromiter((prid[tuple(row)] for row in h),dtype=np.int16,count=N))
    ext.append(np.stack([np.bitwise_or.reduce(np.where((p>>fr)&1,1<<to,0),axis=1)
                         for p in range(128)]).astype(np.uint8))
print("labelled interfaces",N,flush=True)
def asint(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
def asarray(x):
    return np.unpackbits(np.frombuffer(x.to_bytes((N+7)//8,'little'),np.uint8),bitorder='little')[:N]
@ft.lru_cache(maxsize=2048)
def localmask(side,d,p,q):
    z=hall(d,p,q)[idxy[side]]
    if p: z &= pc[ext[side][p]]>=3-q.bit_count()
    return asint(z)
@ft.lru_cache(maxsize=1024)
def nocross(p,b):
    return asint((ext[0][p]&b)==0)

for ords,H,ds in sorted(left):
    g=groups(H)
    dx=tuple(4-len(z) for z in g[:7]); dy=tuple(4-len(z) for z in g[7:])
    cover=np.zeros(N,np.uint8); bycut=[]; digest=hashlib.sha256()
    for z in ds:
        unions=0; row=[]
        for i in z:
            p,q,b,t=map(int,(A[i],Q[i],B[i],T[i]))
            good=localmask(0,dx,p,q)&localmask(1,dy,b,t)&nocross(p,b)
            unions|=good; row.append(good)
        bycut.append(row)
        digest.update(unions.to_bytes((N+7)//8,'little'))
        cover+=asarray(unions)
    top=np.flatnonzero(cover==11)
    print("order/H",ords,H,"domain totals",sum(map(len,ds)),
          "common-interface support histogram",np.bincount(cover,minlength=12).tolist(),
          "sha256",digest.hexdigest(),flush=True)
    stats2=C.Counter()
    if len(top)<=2000:
        # Filter all the witnesses simultaneously at every star AGAIN,
        # now conditional on the same labelled interface in all domains.
        for j0 in top:
            j=int(j0)
            d=[z[np.fromiter(((v>>j)&1 for v in row),dtype=bool,count=len(z))]
               for z,row in zip(ds,bycut)]
            out=pack(H,d)
            if out is None: stats2['fixed-interface star failure']+=1
            else:
                stats2['remaining']+=1
                if stats2['remaining']==1:
                    print("first remaining interface",ints[j],"mark counts",list(map(len,out)),flush=True)
        print("all-11 interfaces after star pass",dict(stats2),flush=True)
print("seconds",round(time.monotonic()-start,2))
```
