```python
import itertools as I, time, math, hashlib
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx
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
ext=[]
for q in Q:
    e=[0]*5
    for j,d in enumerate((1,0,4,1,0)):e[q[j]]=q[d]
    ext.append(e)
mx=spec(5,ext);pool={};byorder=defaultdict(set);cnt=Counter()
for n,edges in caps():
    cnt[n]+=1; pl=plan(n,edges)
    k=ev(pl,5,range(5),mx)
    if not k:continue
    b=o=0
    for p,l,sp in fs:b|=ev(pl,4,p,sp)<<o;o+=l
    a=np.unpackbits(np.frombuffer(b.to_bytes(1297,"little"),dtype=np.uint8),bitorder="little")
    packed=np.packbits(a[take],axis=1,bitorder="little")
    if n==5:pent=packed[0].tobytes()
    for j in range(120):
        if k>>j&1:
            t=packed[j].tobytes();pool.setdefault(t,(n,edges,Q[j]));byorder[n].add(t)
assert len(pool)==11452 and len(byorder[5])==1
fp=next(iter(byorder[5]))
adj=[[5]+[(i+d)%5 for d in range(1,5)] for i in range(5)]+[list(range(5))]
ix=np.arange(N)
def big(a):return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def small(b):return np.unpackbits(np.frombuffer(b,dtype=np.uint8),bitorder="little")[:L]
cm=big(np.isin(ix,codes(R)))
em=[[big(ix//12**j%12==k) for k in range(12)] for j in range(5)]
pair=list(I.permutations(range(4),2));rev=[pair.index((b,a)) for a,b in pair]
@lru_cache(maxsize=256)
def expand(t):return big(small(t)[orbit])
def join(dom,limit):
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
            v=x&-x;x^=v;code=v.bit_length()-1;out[i]=code;ns=ds[:]
            for j in rem:
                k=code//12**adj[i].index(j)%12
                ns[j]&=em[adj[j].index(i)][rev[k]]
                if not ns[j]:break
            else:
                r=dfs(ns,rem,False)
                if r is not False:return r
        return False
    return tuple(out) if dfs(dom,list(range(6)),True) is True else None

def graph(parts,ad):
    es=[];ps=[];off=0
    for n,edges,q in parts:
        es.extend((off+u,off+v) for u,v in edges)
        ps.append([off+n-5+j for j in q]);off+=n
    for i,ns in enumerate(ad):
        for d,j in enumerate(ns):
            if i<j:es.append((ps[i][d],ps[j][ad[j].index(i)]))
    nb=[[] for _ in range(off)]
    for u,v in es:nb[u].append(v);nb[v].append(u)
    assert nx.is_connected(nx.Graph(es)) and all(len(set(ns))==len(ns)==3 for ns in nb)
    return es,nb,ps
def coloring(es,nb,k,units=()):
    def var(u,x):return 1+k*u+x
    C=[[var(u,x)] for u,x in units]
    for u,v in es:C.extend([-var(u,x),-var(v,x)] for x in range(k))
    bad=[t for t in I.product(range(k),repeat=3) if len(set(t))!=2]
    for u,ns in enumerate(nb):
        C.append([var(u,x) for x in range(k)])
        C.extend([-var(u,x),-var(u,y)] for x,y in I.combinations(range(k),2))
        C.extend([-var(v,x) for v,x in zip(ns,t)] for t in bad)
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        if s.solve():
            m=set(s.get_model())
            c=[next(x for x in range(k) if var(u,x) in m) for u in range(len(nb))]
            assert all(c[u]!=c[v] for u,v in es) and all(len({c[v] for v in ns})==2 for ns in nb)
            assert all(c[u]==x for u,x in units)
            return c
        proof=s.get_proof() or []
    # Independent RUP checker. Keeping deleted clauses only strengthens propagation.
    def rup(cl):
        known={-x for x in cl}
        while True:
            last=len(known)
            if any(-x in known for x in known):return True
            for d in C:
                if any(x in known for x in d):continue
                live=[x for x in d if -x not in known]
                if not live:return True
                if len(live)==1:known.add(live[0])
            if len(known)==last:return False
    for line in proof:
        if line.startswith("d"):continue
        cl=list(map(int,line.split()));assert cl.pop()==0 and rup(cl);C.append(cl)
    assert rup([])
    print("checked full CNF UNSAT proof",len(proof),hashlib.sha256("\n".join(proof).encode()).hexdigest(),flush=True)
    return None

seed=[(0,2),(0,3),(1,4),(1,5)]
for z,(u,v) in enumerate([(0,2),(1,4),(2,5),(3,5),(3,4)],6):seed.extend([(u,z),(z,v)])
sadj=[[j for j in range(6) if j!=i] for i in range(6)]
es,nb,ps=graph([(11,seed,range(5))]*6,sadj)
c=coloring(es,nb,4)
print("six explicit identical seeds, ascending neighbour ports, four-colouring",
      ["".join(map(str,c[j:j+11])) for j in range(0,66,11)],flush=True)

pinf=(5,tuple((i,(i+1)%5) for i in range(5)),tuple(range(5)))
def graphsolve(ts):
    parts=[pool[t] for t in ts[:5]]+[pinf]
    es,nb,ps=graph(parts,adj)
    c=coloring(es,nb,4)
    if c is None:
        plant=[[(i+d)%5 for d in (0,1,3,2,4)] for i in range(5)]+[[(i+1)%5 for i in range(5)]]
        c5=coloring(es,nb,5,[(v,x) for ends,cs in zip(ps,plant) for v,x in zip(ends,cs)])
        assert c5 is not None
        print("COUNTEREXAMPLE parts (order, edges, permutation of last five vertices)",parts,
              "global five-colouring",c5,flush=True)
        raise SystemExit
    return tuple(sum(12**d*pair.index((c[ps[i][d]],c[ps[j][adj[j].index(i)]])) for d,j in enumerate(adj[i])) for i in range(6))

# Every K6 relabelling yields another simultaneous join assignment. Use
# only those whose reindexed rows pass the actual tables of the fixed caps.
trans=[]
for pm in I.permutations(range(6)):
    source=[0]*30
    for i,ns in enumerate(adj):
        for j,t in enumerate(ns):source[5*pm[i]+adj[pm[i]].index(pm[t])]=5*i+j
    trans.append(source)
trans=np.array(trans).reshape(-1,6,5)
revnp=np.array(rev)
class Domain:
    def __init__(self,items):
        self.t=sorted(set(items),key=lambda t:(int.from_bytes(t,'little').bit_count(),t))
        self.n=len(self.t);self.all=(1<<self.n)-1
        a=np.unpackbits(np.frombuffer(b''.join(self.t),np.uint8).reshape(-1,1297),axis=1,bitorder='little')[:,:L]
        self.f=a.sum(axis=0)
        self.m=[int.from_bytes(v.tobytes(),'little') for v in np.packbits(a.T,axis=1,bitorder='little')]
        self.filters=[big((self.f*100>=self.n*p)[orbit]) for p in (94,83,67,45)]
P=Domain([fp]);Inf=Domain([pent])
small7=Domain(byorder[7]|byorder[5])
non9=Domain(byorder[7]|byorder[9])
non11=Domain(byorder[7]|byorder[9]|byorder[11])
print("finite domains incl-pent <=7 / nonpent <=9 / nonpent <=11",
      small7.n,non9.n,non11.n,"finite pent equals a nonpent table",fp in non11.t,flush=True)

class Budget(Exception):pass
def cover(label,roles,budget):
    deadline=min(start+281,time.monotonic()+budget)
    order=sorted([i for i in range(5) if roles[i].n>1],key=lambda i:roles[i].n)
    dom=[roles[i] for i in order];d=len(dom)
    lib=[[] for _ in range(d+1)];seen=[set() for _ in lib]
    leaves=fallback=largest=0;front=[0]*d
    tail=[math.prod(v.n for v in dom[j+1:]) for j in range(d)]
    def store(l,b):
        if b not in seen[l]:seen[l].add(b);lib[l].append(b)
    def witness(sel):
        nonlocal leaves,fallback,largest
        ts=[fp]*5+[pent]
        for i,j,D in zip(order,sel,dom):ts[i]=D.t[j]
        ds=list(map(expand,ts));out=None
        for f in range(4):
            cut=[x if v.n==1 else x&v.filters[f] for x,v in zip(ds,roles)]
            if all(cut):
                out=join(cut,75)
                if out is not None:break
        if out is None:
            fallback+=1;out=graphsolve(ts)
        assert all(small(t)[orbit[c]] for t,c in zip(ts,out))
        digits=(np.array(out)[:,None]//p12%12).ravel()
        X=digits[trans]
        for i in range(6):
            for h,j in enumerate(adj[i]):
                if i<j:assert np.all(revnp[X[:,i,h]]==X[:,j,adj[j].index(i)])
        rr=orbit[X@p12]
        good=np.ones(len(rr),bool);score=np.zeros(len(rr))
        for i,v in enumerate(roles):
            sizes=v.f[rr[:,i]];good &= sizes>0
            score+=np.log(np.maximum(1,sizes))
        assert good[0]
        cand=np.flatnonzero(good)
        perm=[0]+list(cand[np.argsort(-score[cand],kind='stable')[:50]])
        for j in perm:
            b=tuple(v.m[rr[j,i]] for i,v in zip(order,dom))
            largest=max(largest,math.prod(x.bit_count() for x in b))
            store(d,b)
        leaves+=1
    # At level l each stored box guarantees all suffix choices. A union
    # covering the next axis contracts to the intersection on the prefix.
    def prove(pref):
        l=len(pref);bits=tuple(1<<i for i in pref)
        remaining=dom[l].all;arr=lib[l+1];at=0;use=[];front[l]=0
        while remaining:
            if time.monotonic()>=deadline:raise Budget
            while at<len(arr) and remaining:
                b=arr[at];at+=1
                if b[l]&remaining and all(x&y for x,y in zip(bits,b)):
                    use.append(b);remaining &= ~b[l]
            front[l]=dom[l].n-remaining.bit_count()
            if remaining:
                j=(remaining&-remaining).bit_length()-1
                if l+1==d:witness(pref+(j,))
                else:prove(pref+(j,))
                assert any(b[l]>>j&1 and all(x&y for x,y in zip(bits,b)) for b in arr[at:])
        if l:
            common=[v.all for v in dom[:l]];remaining=dom[l].all
            while remaining:
                b=max(use,key=lambda b:(b[l]&remaining).bit_count())
                assert b[l]&remaining
                remaining &= ~b[l]
                for i in range(l):common[i]&=b[i]
            assert all(x&y for x,y in zip(bits,common))
            store(l,tuple(common))
        front[l]=0
    universe=math.prod(x.n for x in dom)
    try:prove(());covered=universe
    except Budget:covered=sum(x*y for x,y in zip(front,tail))
    print("COVER",label,"certified at least",covered,"of",universe,"COMPLETE",covered==universe,
          "joint solves",leaves,"expanded graph fallbacks",fallback,"box counts by arity",
          list(map(len,lib))[1:],"largest leaf box",largest,"elapsed",round(time.monotonic()-start,1),flush=True)

def setup(mapping):return [mapping.get(i,P) for i in range(5)]+[Inf]
cover("one nonpent through 11",setup({0:non11}),8)
for j in (1,2):
    cover("two nonpent through 11 at 0,"+str(j),setup({0:non11,j:non11}),26)
for sites in ((0,1,2),(0,1,3)):
    cover("three nonpent through 9 at "+str(sites),setup(dict.fromkeys(sites,non9)),28)
cover("one nonpent <=11 at 0 and four unrestricted <=7",setup({0:non11,**dict.fromkeys(range(1,5),small7)}),75)
for sites in ((0,1,2),(0,1,3)):
    cover("three nonpent through 11 at "+str(sites),setup(dict.fromkeys(sites,non11)),40)
if time.monotonic()<start+255:
    cover("all five sites nonpent through 9",setup(dict.fromkeys(range(5),non9)),start+280-time.monotonic())
```
