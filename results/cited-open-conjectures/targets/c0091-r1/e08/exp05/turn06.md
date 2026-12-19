```python
import itertools as I, math, time
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
Q = list(I.permutations(range(5)))
def canon(a):
    d = {}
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
def matrix(ts):return np.stack([small(t) for t in ts])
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
        check(out,adj)
        assert all((dom[i]>>c)&1 for i,c in enumerate(out))
        return tuple(out)
    return r
def check(out,adj):
    assert all(rev[out[i]//12**d%12]==out[j]//12**adj[j].index(i)%12
               for i in range(6) for d,j in enumerate(adj[i]))

# Three fixed anchor sites. Look for an ENTIRE family of completions
# of the three independent, unassigned edges of the residual triangle.
A=matrix(list(pools[0]))
common=np.flatnonzero(A.all(axis=0))
print("mono common shapes",Counter((canon(rows[j][:5]),tuple(sorted(Counter(rows[j][5:]).values()))) for j in common),flush=True)
cs=set(common)
anchor_ok=all(int(LOOK[np.array((i,)*5+tuple(x for x in range(3) if x!=i)+tail)@pw]) in cs
              for i in range(3) for tail in I.product([x for x in range(3) if x!=i],repeat=3))
if anchor_ok:
    Z=np.zeros((len(A),12,12),dtype=bool)
    for p0 in I.product(*[[x for x in range(3) if x!=j] for j in range(3)]):
        pre=sum(12**j*pair.index((p0[j],j)) for j in range(3))
        idx=pre+np.arange(12)[:,None]*12**3+np.arange(12)[None,:]*12**4
        Z |= A[:,orbit[idx]].astype(bool)
    def minima(arr):
        out=[]
        for x in sorted(set(arr),key=int.bit_count):
            if not any(x&y==y for y in out):out.append(x)
        return out
    def unpack(x):return np.unpackbits(np.frombuffer(x.to_bytes(18,"little"),dtype=np.uint8),bitorder="little").reshape(12,12)
    types=[big(z.ravel()) for z in Z]
    cnt=Counter(types);mi=minima(types)
    def misses(T):
        # Rows at 3: (34,35), at 4: (43,45), at 5: (53,54).
        # Ordinary matrix multiplication counts possible joins on 34.
        mats=np.array([unpack(t) for t in T],dtype=np.uint8)
        m1=mats[:,rev,:];m2=mats[:,rev,:][:,:,rev]
        miss=0;first=None
        for i,x in enumerate(mats):
            prod=(x.T@m1)>0
            for j,r in enumerate(prod):
                bad=~np.any(r[None,:,:]&m2,axis=(1,2))
                miss+=int(bad.sum())
                if bad.any() and first is None:first=(i,j,int(np.flatnonzero(bad)[0]))
        return miss,first
    print("mono projected triangle distinct/minimal/sizes",len(cnt),len(mi),min(t.bit_count() for t in types),max(t.bit_count() for t in types),
          "minimal triples failing",misses(mi) if len(mi)<=250 else "not enumerated",flush=True)
    # Exact count for fixed anchors even if some minimal triples fail.
    TM=list(cnt);M=np.array([unpack(t) for t in TM]);freq=np.array([cnt[t] for t in TM],np.int64)
    # Test the third site by intersecting bitsets of tables accepting each row.
    coverbits=[big(col) for col in M.reshape(-1,144).T]
    ALL=(1<<len(TM))-1;badcount=0;badtypes=0
    @lru_cache(maxsize=50000)
    def missing(mask):
        accepted=0
        while mask and accepted!=ALL:
            v=mask&-mask;mask^=v;accepted|=coverbits[v.bit_length()-1]
        bad=ALL^accepted;w=0
        while bad:
            v=bad&-bad;bad^=v;w+=int(freq[v.bit_length()-1])
        return w
    for i,x in enumerate(M):
        rr=(x.T@M[:,rev,:])>0
        for j,r in enumerate(rr[:,rev,:][:,:,rev]):
            w=missing(big(r.ravel()))
            if w:badtypes+=1;badcount+=w*int(freq[i])*int(freq[j])
    print("fixed three mono anchors: restricted misses",badcount,"of",1350**3,
          "ordered full sextuples covered",(1350**3-badcount)*1350**3,flush=True)
else: print("three fully independent monochromatic anchors NOT justified",flush=True)

# Exact cover at the mixed small cutoff, with an explicit set of still
# uncovered tuples. A finite pentagon is NOT ordered like the infinity one.
tiny=[t for t,(h,j) in pools[1].items() if records[h][0]<=7]
fp=next(t for t,(h,j) in pools[1].items() if records[h][0]==5)
assert len(tiny)==16 and fp!=pent
A=matrix(tiny).T;z=tiny.index(fp);U=np.ones((16,)*5,np.bool_);U[(z,)*5]=False
F=A.sum(axis=1);filt=[big((F>=k)[orbit]) for k in (15,14,12,10,8,5,0)]
accept=[np.flatnonzero(row) for row in A]
def rot(out):
    for h in range(5):
        e=sum((out[5]//12**i%12)*12**((i+h)%5) for i in range(5))
        yield tuple(out[(i-h)%5] for i in range(5))+(e,)
def graphsolve(ts,mode):
    adj=(adj0,adj1)[mode]; es=[];ps=[];off=0
    for i,t in enumerate(ts):
        h,j=pools[mode][t] if i<6-mode else (0,0)
        n,local=records[h];es.extend((u+off,v+off) for u,v in local)
        ps.append([off+n-5+d for d in Q[j]]);off+=n
    for i in range(6):
        for d,j in enumerate(adj[i]):
            if j>i:es.append((ps[i][d],ps[j][adj[j].index(i)]))
    nb=[[] for _ in range(off)]
    for u,v in es:nb[u].append(v);nb[v].append(u)
    assert all(len(set(ns))==len(ns)==3 for ns in nb)
    def var(u,k):return 4*u+1+k
    C=[]
    for u,v in es:C.extend([-var(u,k),-var(v,k)] for k in range(4))
    for u,ns in enumerate(nb):
        C.append([var(u,k) for k in range(4)])
        C.extend([-var(u,k),-var(u,l)] for k,l in I.combinations(range(4),2))
        C.extend([-var(v,k) for v,k in zip(ns,ks)] for ks in I.product(range(4),repeat=3) if len(set(ks))!=2)
    with Solver(name='g4',bootstrap_with=C) as s:
        if not s.solve():
            print("RECHECK",mode,[(records[pools[mode][t][0]],Q[pools[mode][t][1]]) for t in ts[:6-mode]],flush=True)
            return None
        mod=set(s.get_model())
    c=[next(k for k in range(4) if var(u,k) in mod) for u in range(off)]
    assert all(c[u]!=c[v] for u,v in es) and all(len({c[v] for v in ns})==2 for ns in nb)
    out=tuple(sum(12**d*pair.index((c[ps[i][d]],c[ps[j][adj[j].index(i)]])) for d,j in enumerate(adj[i])) for i in range(6))
    check(out,adj);return out
vis=boxes=fallback=largest=0
while U.any() and time.monotonic()-start<225:
    sel=np.unravel_index(U.argmax(),U.shape)
    ts=[tiny[j] for j in sel]+[pent];ds=list(map(expand,ts))
    for f in filt:
        dom=[x&f for x in ds[:5]]+ds[5:]
        if all(dom):
            out=join(dom,adj1,70)
            if isinstance(out,tuple):break
    else:
        fallback+=1;out=graphsolve(ts,1)
        if out is None:break
    assert all(small(t)[orbit[x]] for t,x in zip(ts,out))
    for w in rot(out):
        check(w,adj1)
        assert small(pent)[orbit[w[5]]]
        ax=[accept[orbit[c]] for c in w[:5]]
        largest=max(largest,math.prod(map(len,ax))-int(all(z in v for v in ax)))
        U[np.ix_(*ax)]=False;boxes+=1
    assert not U[sel];vis+=1
print("mixed order <=7: universe, uncovered, individually solved, boxes, largest box, full graph fallbacks",
      16**5-1,int(U.sum()),vis,boxes,largest,fallback,"elapsed",round(time.monotonic()-start,1),flush=True)
# Resolve *all* smallest-table monochromatic homogeneous sextuples,
# including hard cases from previously limited row DFS, by full graph SAT.
ts=list(pools[0])
smin=min(int.from_bytes(t,'little').bit_count() for t in ts)
hard=[t for t in ts if int.from_bytes(t,'little').bit_count()==smin]
ok=0
for t in hard:
    if time.monotonic()-start>285:break
    out=graphsolve([t]*6,0)
    if out is None:break
    assert all(small(t)[orbit[c]] for c in out);ok+=1
print("mono smallest table size / number / diagonal sextuples full graph SAT",smin,len(hard),ok,flush=True)
```
