```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
import hashlib, time
import networkx as nx
import numpy as np

def rooted(g,v,p):
    return "("+"".join(sorted(rooted(g,w,v) for w in g[v] if w!=p))+")"

@lru_cache(None)
def trees(n):
    T={}
    for g in nx.nonisomorphic_trees(n):
        co=nx.bipartite.color(g)
        for side in (0,1):
            X=sorted(v for v in g if co[v]==side)
            T.setdefault(min(rooted(g,v,-1) for v in X),(g,X))
    return sorted(T.items())

def forests():
    i=-1
    for p,q in [(8,6),(7,7)]:
        for j,(s,(g,A)) in enumerate(trees(p)):
            for k,(t,(h,B)) in enumerate(trees(q)):
                if (p==q and k<j) or len(A)+len(B)!=7: continue
                i+=1
                X=A+[p+b for b in B]
                order=X+sorted(set(range(14))-set(X))
                H=nx.Graph()
                H.add_nodes_from((v,{"x":v<7}) for v in range(14))
                for f,off in [(g,0),(h,p)]:
                    H.add_edges_from((order.index(u+off),order.index(v+off)) for u,v in f.edges)
                E=sorted((max(u,v),min(u,v)) for u,v in H.edges)
                assert len(E)==12 and all(y>=7>x for y,x in E)
                yield i,p,H,E

def distributions(H,E):
    cap=[9-int(H.degree(v)==1) for v in range(14)]
    comps=sorted((sorted(C) for C in nx.connected_components(H)),key=min)
    if max(dict(H.degree()).values())>4: return None
    parts=[]
    for C in comps:
        J=[j for j,(y,x) in enumerate(E) if y in C]
        slack=sum(cap[v] for v in C)-10*len(J)
        if slack<0: return None
        branches=[]
        for j in J:
            y,x=E[j]
            H.remove_edge(y,x)
            P=sorted(nx.node_connected_component(H,y))
            H.add_edge(y,x)
            branches.append((P,1+sum(cap[v] for v in P)-10*(len(P)-1)))
        options=set()
        for unused in combinations_with_replacement(C,slack):
            sizes=tuple(top-sum(v in P for v in unused) for P,top in branches)
            if all(2<=s<=10 for s in sizes):
                options.add(sizes)
        if not options: return None
        parts.append((J,sorted(options)))
    return parts

def pack(a,b,c,N,d,e):
    return ((((a*7+b)*7+c)*128+N)*7+d)*7+e

data=np.array([(a,b,c,sum(1<<j for j in T),d,e)
    for a in range(7) for b,c in combinations([i for i in range(7) if i!=a],2)
    for T in combinations(range(7),3) for d,e in permutations(range(7),2)],dtype=np.int32).T
key=pack(*data)
idx=np.argsort(key)
a,b,c,N,d,e=(np.ascontiguousarray(v[idx]) for v in data)
key=key[idx]
typ=((N>>d)&1)+((N>>e)&1)
n=len(key)
assert n==154350 and np.all(key[1:]>key[:-1])

def reps(H):
    ids=np.arange(n,dtype=np.int32)
    stab=np.ones(n,dtype=np.int32)
    aut=0
    for m in nx.isomorphism.GraphMatcher(H,H,node_match=lambda l,r:l["x"]==r["x"]).isomorphisms_iter():
        aut+=1
        if all(m[i]==i for i in range(14)): continue
        px=np.array([m[i] for i in range(7)],np.int32)
        py=np.array([m[i+7]-7 for i in range(7)],np.int32)
        pm=np.array([sum(1<<int(py[j]) for j in range(7) if s>>j&1) for s in range(128)],np.int32)
        v,w=px[b[ids]],px[c[ids]]
        f,g=py[d[ids]],py[e[ids]]
        k=pack(px[a[ids]],np.minimum(v,w),np.maximum(v,w),pm[N[ids]],np.where(v<w,f,g),np.where(v<w,g,f))
        stab[ids]+=k==key[ids]
        ids=ids[k>=key[ids]]
    assert np.all(aut%stab[ids]==0)
    weight=aut//stab[ids]
    assert [int(weight[typ[ids]==t].sum()) for t in range(3)]==[44100,88200,22050]
    return ids

pc=np.array([i.bit_count() for i in range(16384)],np.int16)
U=np.arange(128,dtype=np.int16)
V=np.arange(7)
inc=((U[:,None]>>V)&1).astype(np.int16)
ALL=(1<<n)-1

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def unpack(s):
    return np.unpackbits(np.frombuffer(s.to_bytes((n+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:n]

def demands():
    x=3-3*(a[:,None]==V)-(b[:,None]==V)-(c[:,None]==V)
    y=3-((N[:,None]>>V)&1)-(d[:,None]==V)-(e[:,None]==V)
    return [(v.astype(np.int16)@inc.T,idx.reshape(-1)) for v,idx in
            (np.unique(m,axis=0,return_inverse=True) for m in (x,y))]
dem=demands()
pairs=[(l,r) for l in range(128) for r in range(128) if not l&r and (127^l^r).bit_count()<=2]
ix=np.full((128,128),-1,dtype=np.int16)
for j,(l,r) in enumerate(pairs): ix[l,r]=j
pl,pr=np.array(pairs,dtype=np.int16).T
base=pc[U,None]-inc
sm=U[None,:] & (127^pl[:,None])
available=np.where(inc[pr][:,None,:]!=0,pc[sm][:,:,None]-inc[sm],base[None,:,:])

@lru_cache(maxsize=4)
def hall(side,cols):
    cap=np.minimum(available,np.array(cols,dtype=np.int16)).sum(axis=2,dtype=np.int16)
    need,idx=dem[side]
    ok=np.empty((len(pl),len(need)),bool)
    for j in range(0,len(pl),32):
        ok[j:j+32]=(need[None,:,:]<=cap[j:j+32,None,:]).all(axis=2)
    unique,inv=np.unique(ok,axis=0,return_inverse=True)
    bs=[bits(v[idx]) for v in unique]
    return [bs[i] for i in inv.reshape(-1)]

def partitions():
    LL=[]; RR=[]
    for i,j in combinations(range(14),2):
        rem=16383^(1<<i)^(1<<j)
        l=(rem-1)&rem
        while l:
            LL.append(l); RR.append(rem^l)
            l=(l-1)&rem
    return np.array(LL,np.uint16),np.array(RR,np.uint16)
LL,RR=partitions()
assert len(LL)==372554

lm=[[bits(((l>>v)&1)!=0) for l in range(128)] for v in (a,b,c)]
rm=[[bits((r&N)!=0) for r in range(128)],
    [bits(((r>>d)&1)!=0) for r in range(128)],
    [bits(((r>>e)&1)!=0) for r in range(128)]]
@lru_cache(maxsize=1024)
def interface_ok(l,r):
    return ALL^(lm[0][l]&rm[0][r] | lm[1][l]&rm[1][r] | lm[2][l]&rm[2][r])

def supports(H,E,parts):
    xok=hall(0,tuple(4-H.degree(j) for j in range(7)))
    yok=hall(1,tuple(4-H.degree(j) for j in range(7,14)))
    cross=np.zeros(len(LL),np.uint16)
    for j,(y,x) in enumerate(E):
        cross|=(((LL>>y)&(RR>>x)&1)<<j)
    single=(cross!=0)&((cross&(cross-1))==0)
    L,R,cr=LL[single],RR[single],cross[single]
    xl,xr,yl,yr=L&127,R&127,L>>7,R>>7
    xx,yy=ix[xl,xr],ix[yr,yl]
    assert min(xx.min(),yy.min())>=0
    size=pc[R]
    out={}
    cnt=[0,0]
    for J,options in parts:
        for k,j in enumerate(J):
            for s in sorted({o[k] for o in options}):
                m=(cr==1<<j)&(size==s)
                sig=0
                cnt[0]+=int(m.sum())
                for h,i,l,r in zip(xx[m].tolist(),yy[m].tolist(),xl[m].tolist(),yr[m].tolist()):
                    if xok[h] and yok[i]:
                        t=xok[h]&yok[i]&interface_ok(l,r)
                        if t:
                            sig|=t
                            cnt[1]+=1
                out[j,s]=sig
    return out,cnt

start=time.monotonic()
audit=hashlib.sha256()
hist=Counter()
for i,p,H,E in forests():
    parts=distributions(H,E)
    if parts is None: continue
    ids=reps(H)
    support,cnt=supports(H,E,parts)
    coherent=ALL
    score=np.zeros(n,np.uint8)
    for J,options in parts:
        for k,j in enumerate(J):
            anysize=0
            for s in {o[k] for o in options}:
                anysize|=support[j,s]
            score+=unpack(anysize)
        union=0
        for opt in options:
            together=ALL
            for j,s in zip(J,opt):
                together &= support[j,s]
            union |= together
        coherent &= union
    pass1=score[ids]==12
    pass2=unpack(coherent)[ids].astype(bool)
    assert np.all(~pass2|pass1)
    for t in range(3):
        at=typ[ids]==t
        for stage,mask in enumerate((at,at&pass1,at&pass2)):
            hist[p,t,stage]+=int(mask.sum())
    audit.update(np.array([i],"<i4").tobytes())
    for (j,s),z in sorted(support.items()):
        audit.update(bytes([j,s])+z.to_bytes((n+7)//8,"little"))
    audit.update(coherent.to_bytes((n+7)//8,"little"))
    print(i,"cut counts",cnt,"max individual",int(score.max()),"all individual",
          np.bincount(typ[ids[pass1]],minlength=3).tolist(),"coherent sizes",
          np.bincount(typ[ids[pass2]],minlength=3).tolist(),"sample keys",
          key[ids[pass2]][:3].tolist(),"sec",round(time.monotonic()-start,1),flush=True)
for p in (8,7):
    for t in range(3):
        print("split",p,14-p,"overlap",t,"orbits / single-cut pass / coherent-size pass",
              [hist[p,t,j] for j in range(3)])
print("support audit",audit.hexdigest())
```
