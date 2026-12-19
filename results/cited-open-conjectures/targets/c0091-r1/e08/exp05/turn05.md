```python
import itertools as I, time, math, random
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
Q=list(I.permutations(range(5)))
def canon(a):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in a)
def caps():
    yield 5,tuple((i,(i+1)%5) for i in range(5))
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
                yield z,tuple(edges)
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
records=[]
for n,edges in caps():
    cnt[n]+=1; pl=plan(n,edges)
    m=ev(pl,6,(0,)*5,mm);k=ev(pl,5,range(5),mx)
    if not (m or k):continue
    b=o=0
    for p,l,sp in fs:b|=ev(pl,4,p,sp)<<o;o+=l
    a=np.unpackbits(np.frombuffer(b.to_bytes(1297,"little"),dtype=np.uint8),bitorder="little")
    packed=np.packbits(a[take],axis=1,bitorder="little")
    if n==5:pent=packed[0].tobytes()
    h=len(records);records.append((n,edges))
    for j in range(120):
        if m or k>>j&1:
            t=packed[j].tobytes()
            if m:pools[0].setdefault(t,(h,j))
            if k>>j&1:pools[1].setdefault(t,(h,j))
assert [len(p) for p in pools]==[1350,11452]
adj0=[[j for j in range(6) if j!=i] for i in range(6)]
adj1=[[5]+[(i+d)%5 for d in range(1,5)] for i in range(5)]+[list(range(5))]
ix=np.arange(N)
def big(a):return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def small(b):return np.unpackbits(np.frombuffer(b,dtype=np.uint8),bitorder="little")[:L]
cm=big(np.isin(ix,codes(R)))
em=[[big(ix//12**j%12==k) for k in range(12)] for j in range(5)]
pair=list(I.permutations(range(4),2));rev=[pair.index((b,a)) for a,b in pair]
@lru_cache(maxsize=256)
def expand(t):return big(small(t)[orbit])
def join(dom,adj,limit):
    nodes=0;out=[-1]*6
    def dfs(ds,left,root):
        nonlocal nodes
        if not left:return True
        i=min(left,key=lambda j:ds[j].bit_count())
        x=ds[i]&cm if root else ds[i]
        rem=[j for j in left if j!=i]
        while x:
            nodes+=1
            if nodes>limit:return None
            v=x&-x;x^=v;code=v.bit_length()-1;out[i]=code
            ns=ds[:]
            for j in rem:
                k=code//12**adj[i].index(j)%12
                ns[j]&=em[adj[j].index(i)][rev[k]]
                if not ns[j]:break
            else:
                r=dfs(ns,rem,False)
                if r is not False:return r
        return False
    r=dfs(dom,list(range(6)),True)
    if r is True:
        for i,c in enumerate(out):
            assert (dom[i]>>c)&1
            for d,j in enumerate(adj[i]):
                assert rev[c//12**d%12]==out[j]//12**adj[j].index(i)%12
        return tuple(out)
    return r
def expanded(ts,mode):
    adj=(adj0,adj1)[mode]; G=nx.Graph();ports=[]
    for i,t in enumerate(ts):
        h,j=pools[mode][t] if i<6-mode else (0,0)
        n,es=records[h];G.add_edges_from(((i,u),(i,v)) for u,v in es)
        ports.append([n-5+x for x in Q[j]])
    for i in range(6):
        for d,j in enumerate(adj[i]):
            if i<j:G.add_edge((i,ports[i][d]),(j,ports[j][adj[j].index(i)]))
    assert nx.is_connected(G) and all(len(G[u])==3 for u in G)
    return G,ports
def graphsolve(ts,mode):
    adj=(adj0,adj1)[mode];G,ps=expanded(ts,mode)
    V=sorted(G); ids={u:[4*j+k+1 for k in range(4)] for j,u in enumerate(V)}
    clauses=[]
    for u in V:
        a=ids[u];clauses+=[a]+[[-x,-y] for x,y in I.combinations(a,2)]
        nb=list(G[u])
        for z in I.product(range(4),repeat=3):
            if len(set(z))!=2:clauses.append([-ids[v][k] for v,k in zip(nb,z)])
    for u,v in G.edges:
        clauses.extend([-x,-y] for x,y in zip(ids[u],ids[v]))
    with Solver(name='g4',bootstrap_with=clauses) as s:
        if not s.solve():
            print("FULL GRAPH UNSAT needs checked proof",mode,[pools[mode].get(t) for t in ts],
                  [records[pools[mode][t][0]] for t in ts[:6-mode]],flush=True)
            return None
        mod=set(s.get_model())
    c={u:next(k for k,x in enumerate(ids[u]) if x in mod) for u in V}
    assert all(c[u]!=c[v] for u,v in G.edges) and all(len({c[v] for v in G[u]})==2 for u in V)
    return tuple(sum(12**d*pair.index((c[i,ps[i][d]],c[j,ps[j][adj[j].index(i)]]))
                     for d,j in enumerate(adj[i])) for i in range(6))
def cover(mode,cut,seconds):
    deadline=time.monotonic()+seconds
    adj=(adj0,adj1)[mode];snum=6-mode
    tables=[t for t,(h,j) in pools[mode].items() if records[h][0]<=cut]
    A=np.stack([small(t) for t in tables]).T.copy()
    K=len(tables);freq=A.sum(axis=1)
    filters=[big((freq*100>=K*p)[orbit]) for p in (99,96,90,78,58,35)]
    # Universal Cartesian cover: the master requests a tuple not covered
    # by any saved compatible row sextuple. A literal at (site,row) can
    # be true only if the one selected table there rejects that row.
    sol=Solver(name="g4"); top=0;site=[]
    for i in range(snum):
        ids=list(range(top+1,top+K+1));top+=K;site.append(ids)
        cnf=CardEnc.equals(ids,1,top_id=top,encoding=EncType.seqcounter)
        top=cnf.nv;sol.append_formula(cnf.clauses)
    if mode: # all-pentagon construction deliberately not a test case
        z=tables.index(pent)
        sol.add_clause([-site[i][z] for i in range(5)])
    reject={};nw=0;largest=0;fallback=0;queries=0;closed=False
    def newbox(row):
        nonlocal top,nw,largest
        rr=[int(orbit[x]) for x in row]
        if mode:assert small(pent)[rr[5]]
        volume=math.prod(int(freq[r]) for r in rr[:snum])
        if mode and all(A[r,z] for r in rr[:snum]):volume-=1
        largest=max(largest,volume)
        ls=[]
        for i,r in enumerate(rr[:snum]):
            if freq[r]==K:continue
            if (i,r) not in reject:
                top+=1;v=top;reject[i,r]=v
                sol.add_clause([-v]+[site[i][j] for j in np.flatnonzero(A[r]==0)])
            ls.append(reject[i,r])
        sol.add_clause(ls);nw+=1
    while time.monotonic()<deadline:
        sol.conf_budget(3000); sat=sol.solve_limited()
        if sat is None:continue
        if not sat:closed=True;break
        model=set(sol.get_model())
        chosen=[next(j for j,x in enumerate(v) if x in model) for v in site]
        ts=[tables[j] for j in chosen]+[pent]*mode
        ds=list(map(expand,ts));out=None
        for filt in filters:
            d=[x&filt for x in ds[:snum]]+ds[snum:]
            if not all(d):continue
            out=join(d,adj,100)
            if isinstance(out,tuple):break
        if not isinstance(out,tuple):
            fallback+=1;out=graphsolve(ts,mode)
            if out is None:break
        assert all(small(t)[orbit[x]] for t,x in zip(ts,out))
        newbox(out);queries+=1
        # Rotate mixed certificates for free. For mono, use transpositions
        # of site labels; reindex ALL local port coordinates accordingly.
        perms=([tuple((i+j)%5 for i in range(5))+(5,) for j in range(1,5)]
               if mode else [tuple(b if i==a else a if i==b else i for i in range(6))
                             for a,b in I.combinations(range(6),2)])
        for pm in perms:
            tr=[0]*6
            for i in range(6):
                for d,j in enumerate(adj[i]):
                    tr[pm[i]]+=(out[i]//12**d%12)*12**adj[pm[i]].index(pm[j])
            newbox(tr)
        if queries in (1,10,50,200,1000):
            print("progress",mode,cut,"queries",queries,"largest exact box",largest,flush=True)
    print("COVER",mode,cut,"K",K,"universe",K**snum-mode,"exhausted",closed,"SAT tuples",
          queries,"boxes",nw,"largest",largest,"graph fallbacks",fallback,flush=True)
    sol.delete()
    return closed
print("catalogue ready",round(time.monotonic()-start,1),flush=True)
cover(1,7,30)
cover(0,11,82)
cover(1,9,55)
cover(1,11,76)
print("elapsed",round(time.monotonic()-start,2))
```
