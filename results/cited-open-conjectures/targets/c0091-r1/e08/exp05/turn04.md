```python
import itertools as I, time, math
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx

start=time.monotonic()
Q=list(I.permutations(range(5)))
def canon(s):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in s)
def caps():
    yield 5,[(i,(i+1)%5) for i in range(5)]
    for g in nx.graph_atlas_g():
        n=len(g)
        if n not in (2,4,6) or not nx.is_connected(g) or max(dict(g.degree()).values())>3:continue
        uv=sorted(tuple(sorted(e)) for e in g.edges())
        aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        def image(core,a):
            return tuple(sorted((min(a[u],a[v]),max(a[u],a[v]),*h) for u,v,*h in core))
        seen=set()
        for hs in I.product(*(range(1,5-max(g.degree(u),g.degree(v))) for u,v in uv)):
            es=[e for e,h in zip(uv,hs) for _ in range(h)]
            rem=[3]*n
            for u,v in es:rem[u]-=1;rem[v]-=1
            if any(d not in (0,2) for d in rem):continue
            core=tuple(sorted(es+[(u,u) for u,d in enumerate(rem) if d]))
            if core in seen:continue
            ims=[image(core,a) for a in aut];seen.update(ims)
            stab=[a for a,im in zip(aut,ims) if im==core];done=set()
            for places in I.combinations_with_replacement(range(len(core)),5):
                h=Counter(places)
                if any(u==v and h[j]<2 for j,(u,v) in enumerate(core)):continue
                if any(core[j]==core[j-1] and (not h[j] or h[j]<h[j-1]) for j in range(1,len(core))):continue
                dec=tuple((*e,h[j]) for j,e in enumerate(core))
                if dec in done:continue
                done.update(image(dec,a) for a in stab);z=n;edges=[]
                for u,v,l in dec:
                    path=[u,*range(z,z+l),v];edges.extend(zip(path,path[1:]));z+=l
                yield z,edges

def spec(k,es):
    a=[[sum(1<<j for j,e in enumerate(es) if e[i]==x) for x in range(k)] for i in range(5)]
    return (1<<len(es))-1,[[sum(row[x] for x in range(k) if m>>x&1) for m in range(1<<k)] for row in a]
def plan(n,es):
    nb=[[] for _ in range(n)]
    for u,v in es:nb[u].append(v);nb[v].append(u)
    ins=set(range(n-5,n));seq=[]
    while len(ins)<n:
        v=max(set(range(n))-ins,key=lambda v:sum(w in ins for w in nb[v]))
        ins.add(v);seq.append(v)
    rank={v:0 for v in range(n-5,n)};rank.update((v,j+1) for j,v in enumerate(seq))
    st=[([],[],[]) for _ in range(1+len(seq))]
    for u,v in es:st[max(rank[u],rank[v])][0].append((u,v))
    for u,b in enumerate(nb):
        s=st[max(rank[w] for w in b)]
        if len(b)==2:s[2].append((u-(n-5),*b))
        else:s[1].append(tuple(b))
    return n,seq,st
def ev(pl,k,p,sp):
    n,seq,steps=pl;full,masks=sp;c=[-1]*(n-5)+list(p);found=0
    def dfs(j,b):
        nonlocal found
        ed,tr,ends=steps[j]
        for u,v in ed:
            if c[u]==c[v]:return
        for u,v,w in tr:
            x,y,z=c[u],c[v],c[w]
            if x==y==z or (x!=y and x!=z and y!=z):return
        for i,u,v in ends:
            x,y=c[u],c[v]
            b &= masks[i][(1<<x)|(1<<y) if x!=y else ((1<<k)-1)&~((1<<x)|(1<<p[i]))]
        if not b&~found:return
        if j==len(seq):found|=b;return
        for x in range(k):
            c[seq[j]]=x;dfs(j+1,b)
            if not b&~found:break
    dfs(0,full);return found
gs=defaultdict(list)
for p in I.product(range(4),repeat=5):
    if canon(p)!=p:continue
    for e in I.product(*[[x for x in range(4) if x!=v] for v in p]):
        if canon(p+e)==p+e:gs[p].append(e)
rows=[p+e for p,V in gs.items() for e in V]
L=len(rows);R=np.array(rows,np.int32);pw=4**np.arange(10,dtype=np.int32)
p12=12**np.arange(5,dtype=np.int32);N=12**5
LOOK=np.full(4**10,-1,np.int32);orbit=np.full(N,-1,np.int32)
def codes(a):
    p,e=a[:,:5],a[:,5:];return (3*p+e-(e>p))@p12
for a in I.permutations(range(4)):
    r=np.array(a,np.int32)[R];LOOK[r@pw]=np.arange(L);orbit[codes(r)]=np.arange(L)
take=[]
for q in Q:
    v=list(np.argsort(q));take.append(LOOK[R[:,v+[5+i for i in v]]@pw])
take=np.array(take)
fs=[(p,len(es),spec(4,es)) for p,es in gs.items()]
mm=spec(6,[(1,2,3,4,5)]); ext=[]
for q in Q:
    e=[0]*5
    for j,d in enumerate((1,0,4,1,0)):e[q[j]]=q[d]
    ext.append(e)
mx=spec(5,ext);pools=[{},{}];cnt=Counter()
for n,edges in caps():
    cnt[n]+=1; pl=plan(n,edges)
    m=ev(pl,6,(0,)*5,mm);k=ev(pl,5,range(5),mx)
    if not (m or k):continue
    b=o=0
    for p,l,sp in fs:b|=ev(pl,4,p,sp)<<o;o+=l
    a=np.unpackbits(np.frombuffer(b.to_bytes(1297,"little"),dtype=np.uint8),bitorder="little")
    packed=np.packbits(a[take],axis=1,bitorder="little")
    if n==5:pent=packed[0].tobytes()
    for j in range(120):
        if m or k>>j&1:
            t=packed[j].tobytes()
            if m:pools[0].setdefault(t,n)
            if k>>j&1:pools[1].setdefault(t,n)
assert list(cnt.values())==[1,6,52,536] and [len(p) for p in pools]==[1350,11452]
print("catalogue rebuilt",round(time.monotonic()-start,1),flush=True)

# A matching of three joins is deliberately LEFT FREE. A partial row fixes
# both ends of each of the other four joins. Its spectrum is the antichain
# of possible free-pair masks over the allowed caps. Two spectra fit iff
# every mask in the first meets every reversed mask in the second.
pairs=list(I.permutations(range(4),2))
rev=[pairs.index((b,a)) for a,b in pairs]
rev_mask=[sum(1<<rev[k] for k in range(12) if s>>k&1) for s in range(4096)]
p4rows=np.array(list(I.product(range(12),repeat=4)),dtype=np.int16)
def pc(seq):return canon(tuple(pairs[k][0] for k in seq)+tuple(pairs[k][1] for k in seq))
rep={}
for z in p4rows.tolist():
    rep.setdefault(pc(z),z)
assert len(rep)==868
p2perm=[]
for perm in I.permutations(range(4)):
    p2perm.append([pairs.index((perm[a],perm[b])) for a,b in pairs])
p2perm=np.array(p2perm)
@lru_cache(None)
def transform(s,j):
    return sum(1<<int(p2perm[j,k]) for k in range(12) if s>>k&1)
def antichain(vals):
    out=[]
    for s in sorted(set(map(int,vals)),key=int.bit_count):
        if not any(t&s==t for t in out):out.append(s)
    return tuple(out)
def matrix(ts):
    return np.unpackbits(np.frombuffer(b"".join(ts),dtype=np.uint8).reshape(len(ts),1297),axis=1,bitorder="little")[:,:L].T.copy()
@lru_cache(None)
def compatible(A,B):
    return all(a&rev_mask[b] for a in A for b in B)
def partial(A,free):
    fixed=[j for j in range(5) if j!=free]
    weights=(1<<np.arange(12)).astype(np.uint16)
    result={};maxcov=0
    for z in rep.values():
        idx=sum(x*12**j for x,j in zip(z,fixed))+np.arange(12)*(12**free)
        col=A[orbit[idx]]
        live=np.any(col,axis=0);maxcov=max(maxcov,np.count_nonzero(live))
        if not live.all():continue
        masks=weights@col.astype(np.uint16)
        anti=antichain(np.unique(masks))
        for j,pp in enumerate(p2perm):
            zz=tuple(map(int,pp[z]))
            result[zz]=tuple(sorted(transform(s,j) for s in anti))
    return fixed,result,int(maxcov)

class Limit(Exception):pass
def matchsolve(G,part,network,match,lim=150000):
    D=[];S=[]
    for i,adj in enumerate(network):
        k=adj.index(match[i]);fixed,data,m=part[G[i],k]
        D.append([tuple(z[fixed.index(d)] if d!=k else -1 for d in range(5)) for z in data]);S.append(list(data.values()))
    if any(not x for x in D):return None,0
    def big(a):return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    domains=[(1<<len(x))-1 for x in D];bm=[]
    for data in D:
        a=np.array(data);bm.append([[big(a[:,d]==k) for k in range(12)] for d in range(5)])
    @lru_cache(None)
    def partner(i,s):
        good={t for t in set(S[i]) if compatible(s,t)}
        return sum(1<<j for j,t in enumerate(S[i]) if t in good)
    root=min(range(6),key=lambda j:len(D[j]))
    k=network[root].index(match[root]);inds=[i for i in range(5) if i!=k]
    seen=set();red=0
    for j,z in enumerate(D[root]):
        key=pc([z[i] for i in inds])
        if key not in seen:seen.add(key);red |= 1<<j
    domains[root]=red;n=0;out=[-1]*6
    def dfs(ds,left):
        nonlocal n
        if not left:return True
        i=min(left,key=lambda j:ds[j].bit_count());x=ds[i];rem=left-{i}
        while x:
            n+=1
            if n>lim:raise Limit
            v=x&-x;x^=v;h=v.bit_length()-1;out[i]=h;ns=ds[:]
            for j in rem:
                if j==match[i]:allowed=partner(j,S[i][h])
                else:allowed=bm[j][network[j].index(i)][rev[D[i][h][network[i].index(j)]]]
                ns[j] &= allowed
                if not ns[j]:break
            else:
                if dfs(ns,rem):return True
        return False
    try:yes=dfs(domains,set(range(6)))
    except Limit:return "limit",n
    if not yes:return None,n
    w=tuple(D[i][h] for i,h in enumerate(out))
    for i,adj in enumerate(network):
        for d,j in enumerate(adj):
            if j==match[i]:assert compatible(S[i][out[i]],S[j][out[j]])
            else:assert rev[w[i][d]]==w[j][network[j].index(i)]
    return w,n

adj0=[[j for j in range(6) if j!=i] for i in range(6)]
adj1=[[5]+[(i+d)%5 for d in range(1,5)] for i in range(5)]+[list(range(5))]
match=[1,0,3,2,5,4]
part={}
def addgroup(name,ts,ks):
    A=matrix(ts);info=[]
    for k in sorted(ks):
        x=partial(A,k);part[name,k]=x;info.append((k,len(x[1]),x[2]))
    print(name,len(ts),"free coordinate / universal labelled partials / best cap coverage",info,flush=True)
ks0={adj0[i].index(match[i]) for i in range(6)}
ks1={adj1[i].index(match[i]) for i in range(5)}
addgroup("M",list(pools[0]),ks0)
ans=matchsolve(["M"]*6,part,adj0,match)
print("mono robust matching certificate",ans,flush=True)
addgroup("P",[pent],{adj1[5].index(match[5])})
for n in (7,9,11):
    name="X"+str(n)
    addgroup(name,[t for t,k in pools[1].items() if k<=n],ks1)
    ans=matchsolve([name]*5+["P"],part,adj1,match)
    print("mixed through",n,"robust matching certificate",ans,flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
